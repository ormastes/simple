"""Exercise the optional section-splitting provider and compare canonical Clang COFF."""
import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile


def check(provider, tools, static_host=None, boxed_host=None):
    ir = Path(__file__).with_name("llvm-coff-section-parity.ll").resolve()
    dll = ctypes.CDLL(str(provider.resolve()))
    emit = dll.simple_llvm_coff_split_object
    emit.restype = ctypes.c_int
    emit.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p,
                     ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_void_p),
                     ctypes.POINTER(ctypes.c_size_t)]
    release = dll.simple_llvm_coff_free
    release.argtypes = [ctypes.c_void_p]
    release.restype = None
    triple = b"x86_64-pc-windows-msvc"

    def generate(source):
        output = ctypes.c_void_p()
        size = ctypes.c_size_t()
        accepted = emit(source, len(source), triple, b"x86-64", b"",
                        ctypes.byref(output), ctypes.byref(size))
        try:
            if accepted:
                if not output or not size.value:
                    raise ValueError("Empty accepted object")
                return ctypes.string_at(output, size.value)
            if output or size.value:
                raise ValueError("Rejected IR produced output")
            return None
        finally:
            release(output)

    source = ir.read_bytes()
    if generate(source.replace(b"uwtable", b'uwtable "target-features"="+avx2"')) is not None:
        raise ValueError("Function target override accepted")
    obj = generate(source)
    if not obj or obj[:2] != b'\x64\x86' or obj[4:8] != bytes(4):
        raise ValueError("Expected deterministic x64 COFF")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        emitted = root / "provider.obj"
        emitted.write_bytes(obj)
        if static_host:
            registered = root / "registered.obj"
            subprocess.run([static_host.resolve(), ir, registered], check=True)
            if registered.read_bytes() != obj:
                raise ValueError("Statically registered provider produced different COFF")
        canonical = root / "canonical.obj"
        link_objects = [emitted, canonical]
        if boxed_host:
            boxed = root / "boxed.obj"
            subprocess.run([boxed_host.resolve(), ir, boxed], check=True)
            if boxed.read_bytes() != obj:
                raise ValueError("Native packed-array bridge produced different COFF")
            link_objects.append(boxed)
        subprocess.run([tools / "clang.exe", "-c", "-x", "ir", "-ffunction-sections",
                        "-fdata-sections", "-O0", "--target=" + triple.decode(),
                        "-march=x86-64", "-o", canonical, ir], check=True)
        reference = bytearray(canonical.read_bytes())
        # Clang uses wall time in the four-byte COFF FileHeader.TimeDateStamp.
        reference[4:8] = bytes(4)
        if reference != obj:
            raise ValueError("COFF bodies differ outside the timestamp")
        info = subprocess.check_output([tools / "llvm-readobj.exe", "--sections", "--symbols",
                                        "--unwind", "--relocations", emitted], text=True)
        for marker in (".CRT$XCA00100", ".CRT$XCC", ".xdata", ".pdata", ".llvm_addrsig",
                       "IMAGE_SCN_LNK_COMDAT", "Associative", "folded", "RuntimeFunction",
                       ".gfids$y", "__guard_dispatch_icall_fptr"):
            if marker not in info:
                raise ValueError("Missing COFF evidence: " + marker)
        for artifact in link_objects:
            image = artifact.with_suffix(".exe")
            subprocess.run([tools / "lld-link.exe", "/subsystem:console", "/defaultlib:libcmt",
                            "/defaultlib:oldnames", "/guard:cf", "/opt:ref",
                            "/out:" + str(image), artifact], check=True)
            load_config = subprocess.check_output([tools / "llvm-readobj.exe",
                                                   "--coff-load-config", image], text=True)
            if "CF_INSTRUMENTED" not in load_config or "CF_FUNCTION_TABLE_PRESENT" not in load_config:
                raise ValueError("Linked image lacks CFG instrumentation")
            if subprocess.run([image]).returncode != 42:
                raise ValueError("Linked executable returned an unexpected result")
    print("LLVM split COFF parity passed")
    if static_host:
        print("Statically registered LLVM provider passed")
    if boxed_host:
        print("Native packed-array LLVM bridge passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("provider", type=Path)
    cli.add_argument("tools", type=Path)
    cli.add_argument("--static-host", type=Path)
    cli.add_argument("--boxed-host", type=Path)
    args = cli.parse_args()
    check(args.provider, args.tools, args.static_host, args.boxed_host)
