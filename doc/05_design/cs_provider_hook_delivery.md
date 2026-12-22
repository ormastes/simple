# Provider approval delivery across processes

## Problem and decision

The hook command, messaging bridge worker and dashboard can run in different processes. The bridge writes observer events into its own memory. The dashboard folds its own observer log by agent and process generation. Atomic SQL publication preserves an event's association with its task, room and agent, but those IDs can survive a restart. Assigning generation 1 or looking up the current PID while draining cannot identify the process that originally sent the event.

For the first delivery path, use the private directory the POSIX smux backend already allocates for each pane launch. The backend keeps this directory in its live pane record alongside session, pane ID, PID and generation. A second launch gets its own directory even when the roster ID and pane slot are reused. This keeps stale-hook isolation independent of a shared in-memory counter.

## First implementation slice

1. **Bind at launch.** Explicitly opt eligible local Claude provider panes into the checkpoint. Set the directory in the child environment only. Resolve the reader's directory against the live session, pane ID and PID, and retain existing launch behavior for other backends.
2. **Publish from hook ingress.** The installed Claude hook invokes the existing hook command. The POSIX wrapper prepares the worker relative to the Caret installation, then runs it with the caller’s original working directory and stdin. Deploy the matching messaging supervisor with the wrapper. Project recognized approval and subsequent clearing events to a compact, bounded checkpoint. Keep existing SQL ingestion, response and retry semantics. Read the launch directory from the launch environment only. Do not record prompts, raw payloads or credentials.
3. **Read during monitoring.** Open only the selected launch's checkpoint using a rooted, bounded operation. A missing, malformed or inaccessible checkpoint provides no evidence. Preserve terminal exit precedence and existing pane observation when no valid checkpoint exists. Avoid loading the shared SQL database or draining its queue on refresh.
4. **Retire with the pane.** Clean up owned checkpoint state when disposing of the private directory. Rename the directory out of its live path before locking and removing the retired checkpoint. A writer already holding the directory may finish before cleanup acquires its lock. Defer cleanup on contention. If the owner process exits before that retry, a private retired directory may remain. A hook arriving after cleanup must not recreate the original directory. A delayed hook using the binding it inherited can update only its original launch. Processes owned by the same OS user are within the same trust boundary.

The checkpoint represents the latest observed state. It cannot reconstruct an event history, restore a dashboard after its own process restarts, or assign the messaging journal a new generation. Record the hook arrival time at ingress, serialize competing updates, and ignore older arrivals that finish late. Prefer the clearing state on equal timestamps. Without a provider sequence number, delivery ordering before ingress is unknown. Limit refresh to one record of at most 96 bytes per monitored live pane; malformed or oversized records are ignored.

## Acceptance and rollout

Use separate processes for the hook sender and dashboard. Keep a peer active, replace the first provider under its original roster ID, then deliver a delayed approval from the old launch. The replacement and peer must continue to show their own states. Deliver an approval from the replacement and observe it waiting; deliver a clearing event and verify it resumes. Check out-of-order delivery, malformed or unbound input, cleanup and process exit. A regression that injects an observer event into dashboard memory verifies classification only.

Record implementation, executed test counts and observed states separately for each provider and backend. The first target is local Claude with the installed hook on POSIX smux. Codex, Kimi, agy, tmux, Windows ConPTY and container or remote launches each require their own verified hook vocabulary and launch binding. A direct CLI answer establishes provider availability only.

The separate-process regression invokes the dashboard launch and monitor commands, substitutes a local test executable for the provider, and invokes the compiled hook worker. It tests process boundaries without consuming a provider subscription. The installed provider plugin and CLI configuration require a separate live check.
