"""Real subprocess checks for the full-matrix Hello build timer."""

import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TIMER = Path(__file__).resolve().parents[1] / "lib" / "profile_build_process.py"


class ProfileBuildProcessTest(unittest.TestCase):
    def measure(self, log, *command):
        receipt = subprocess.run(
            [sys.executable, str(TIMER), str(log), *command],
            check=True,
            text=True,
            capture_output=True,
        )
        return receipt.stdout.split()

    def test_keeps_exit_status_peak_rss_and_ordered_output(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "child output.log"
            wall, rss, status = self.measure(
                log,
                sys.executable,
                "-c",
                'import sys; print(sys.argv[1], flush=True); '
                'print("stderr", file=sys.stderr, flush=True); sys.exit(17)',
                "argument with spaces",
            )
            self.assertGreater(int(wall), 0)
            self.assertGreater(int(rss), 0)
            self.assertEqual(status, "17")
            self.assertEqual(log.read_text(), "argument with spaces\nstderr\n")

    def test_markerless_clock_header_must_be_within_process_bounds(self):
        spec = importlib.util.spec_from_file_location("profile_build_process", TIMER)
        profiler = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(profiler)
        with tempfile.TemporaryDirectory() as directory:
            trace_base = Path(directory) / "trace"
            for origin, expected in ((99, "clock_outside_process_bounds"),
                                     (100, "available"), (150, "available"),
                                     (200, "available"),
                                     (201, "clock_outside_process_bounds")):
                with self.subTest(origin=origin):
                    trace_base.with_suffix(".41").write_text(
                        f"[build-trace-clock] pid=41 origin_monotonic_ms={origin}\n",
                        encoding="utf-8",
                    )
                    self.assertEqual(
                        profiler.read_worker_spans(trace_base, 41, 100, 200),
                        (expected, [], 0),
                    )

    def test_worker_phase_spans_stay_within_recorded_worker_lifetime(self):
        spec = importlib.util.spec_from_file_location("profile_build_process", TIMER)
        profiler = importlib.util.module_from_spec(spec)
        with tempfile.TemporaryDirectory() as directory:
            spec.loader.exec_module(profiler)
            trace_base = Path(directory) / "trace"
            trace_base.with_suffix(".41").write_text(
                "[build-trace-clock] pid=41 origin_monotonic_ms=100\n",
                encoding="utf-8",
            )
            cases = (
                (40, 60, 10, 20, False),  # Before worker start.
                (5, 15, 20, 30, False),   # After worker completion.
                (15, 60, 10, 20, False),  # Straddles start.
                (5, 25, 20, 30, False),   # Straddles completion.
                (5, 60, 10, 20, True),
                (10, 20, 10, 20, True),  # Inclusive endpoints.
                (5, None, 10, 20, True), # Incomplete worker trace.
            )
            for start, done, parse_start, parse_done, credited in cases:
                with self.subTest(start=start, done=done, parse_start=parse_start, parse_done=parse_done):
                    events = [(start, "worker:start"),
                              (parse_start, "driver:stage_parse:start"),
                              (parse_done, "driver:parse:done")]
                    if done is not None:
                        events.append((done, "worker:done"))
                    trace_base.with_suffix(".42").write_text(
                        "[build-trace-clock] pid=42 origin_monotonic_ms=100\n"
                        + "".join(f"[build-trace] +{ms}ms {name}\n" for ms, name in sorted(events)),
                        encoding="utf-8",
                    )
                    status, spans, workers = profiler.read_worker_spans(trace_base, 41, 100, 200)
                    self.assertEqual((status, workers), ("available", 1))
                    expected = [(42, "parsing", 100 + parse_start, 100 + parse_done)] if credited else []
                    self.assertEqual(spans, expected)

    def test_invalid_worker_completion_is_unavailable(self):
        spec = importlib.util.spec_from_file_location("profile_build_process", TIMER)
        profiler = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(profiler)
        with tempfile.TemporaryDirectory() as directory:
            trace_base = Path(directory) / "trace"
            trace_base.with_suffix(".41").write_text(
                "[build-trace-clock] pid=41 origin_monotonic_ms=100\n", encoding="utf-8"
            )
            for completions in ((5,), (60, 70)):
                with self.subTest(completions=completions):
                    trace_base.with_suffix(".42").write_text(
                        "[build-trace-clock] pid=42 origin_monotonic_ms=100\n"
                        "[build-trace] +10ms worker:start\n"
                        + "".join(f"[build-trace] +{ms}ms worker:done\n" for ms in completions),
                        encoding="utf-8",
                    )
                    self.assertEqual(
                        profiler.read_worker_spans(trace_base, 41, 100, 200),
                        ("invalid_worker_completion", [], 0),
                    )

    def test_missing_command_has_a_diagnostic_and_unavailable_rss(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "launch error.log"
            missing = Path(directory) / "missing-program.exe"
            wall, rss, status = self.measure(log, str(missing))
            self.assertGreaterEqual(int(wall), 0)
            self.assertEqual(rss, "unavailable")
            self.assertEqual(status, "127")
            self.assertIn(missing.name, log.read_text())


if __name__ == "__main__":
    unittest.main()
