# The Simple interpreter does not bind `rt_cli_get_args` and `rt_exit`

Status: CLOSED (fixed; verified 2026-12-29 on Stage-2 rc.86). Found 2026-12-25 on release `865e737ea64`.

## Observed

A program run by the self-hosted CLI stops with `unbound extern function: rt_cli_get_args (no runtime binding)`,
or the same for `rt_exit`. A bare `exit(code)`, which native code routes to `rt_exit`, stops with
`function 'exit' not found`.

## `rt_exit` was unbound by design

`interpreter_run_abi.spl` left it out because a pass-through to the runtime ends the process that hosts the
interpreter: the CLI, or a spec run that interprets a program. That reason stays valid, so it is still not a
pass-through.

## Fix

- `rt_cli_get_args` returns the vector of `sys_get_args`: the script path, then the words. Natively the two are one
  vector as well.
- `rt_exit`, `rt_cli_exit` and `exit` return a `ControlFlow` error named `exit`. Calls, loops and closures pass it on.
  `interpret_pipeline` turns it into the program's status, the low byte of the code.
- `defer` bodies are not run, as with the native exit.
- An exit in a module initializer ends the program at once. Other initializer errors are still tried again.
- A program that exits early gets no `SPEC FILE VERDICT:` line. That alone was not enough: the runner does not ask for
  the line when the evidence file is clean, so a spec with a passed example and then `exit(0)` was counted as passed,
  as a single file and in a directory. The run command now ends such a spec with status 1.
  The admitted trace epoch reports it as a runtime error.
- `simple -c` and `ffi-gen` return the status. Before, any completed run counted as 0.
- An extern without a binding still raises (owner decision 2026-12-04).

## Evidence

Rust seed runs the specs; the programs run in the Simple interpreter.

| Spec | Before | After |
|---|---|---|
| `test/01_unit/compiler/backend/interpreter_program_args_and_exit_spec.spl` | 2 of 8 | 10 of 10 |
| `test/02_integration/app/cli/interpreted_program_exit_status_spec.spl` | 0 of 2 | 2 of 2 |
| `test/01_unit/app/io/cli_run_spec_verdict_line_spec.spl` | 6 of 8 | 8 of 8 |

Two cases of the first spec were added later: the bare `exit(code)`, and an exit in the run that reports a stuck module
initializer (it was relabelled, so the program ended with status 1).

## To close

A self-hosted CLI built from a source with this fix runs a program that reads `rt_cli_get_args` and ends with
`rt_exit(3)`: the words arrive and the status is 3.

## Other unbound externs of `src/app`

267 externs that a file under `src/app` declares and calls have no binding. Externs that a program reaches only through
`src/lib` are not counted. Method: the names that do not occur in the interpreter's sources, each then asked at the
dispatcher with no arguments; 18 `rt_cuda_*` names were answered there and are not listed. Each needs its own
decision on ownership, blocking and handles, so none was bound here.

- `other` (32): GetDiskFreeSpaceExW, coverage_check, coverage_class, coverage_func, coverage_generate, coverage_report, coverage_scan, coverage_summary, current_timestamp, eprint_raw, sffi_regex_captures, sffi_regex_find, sffi_regex_find_all, sffi_regex_is_match, sffi_regex_replace, sffi_regex_replace_all, sffi_regex_split, sffi_regex_split_n, simpleos_current_cs, simpleos_guest_arch_id, simpleos_user_context_ok, spl_alloc_buffer, spl_cstr_to_str, spl_free_buffer, spl_read_bytes, spl_read_i32, spl_read_ptr, spl_read_u8, spl_str_to_cstr, spl_write_bytes, spl_write_u8, stdout_write
- `rt_metal` (25): rt_metal_alloc_buffer, rt_metal_buffer_download, rt_metal_buffer_upload, rt_metal_commit_command_buffer, rt_metal_compile_shader, rt_metal_create_command_buffer, rt_metal_create_command_queue, rt_metal_create_compute_encoder, rt_metal_create_compute_pipeline, rt_metal_create_device, rt_metal_destroy_command_buffer, rt_metal_destroy_command_queue, rt_metal_destroy_compute_encoder, rt_metal_destroy_device, rt_metal_destroy_pipeline, rt_metal_destroy_shader, rt_metal_device_count, rt_metal_device_name, rt_metal_dispatch_compute, rt_metal_end_compute_encoder, rt_metal_free_buffer, rt_metal_get_last_error, rt_metal_is_available, rt_metal_set_buffer, rt_metal_wait_completed
- `rt_gamepad` (20): rt_gamepad_axis_data, rt_gamepad_button_data, rt_gamepad_button_is_pressed, rt_gamepad_count, rt_gamepad_event_free, rt_gamepad_event_get_axis, rt_gamepad_event_get_button, rt_gamepad_event_get_gamepad_id, rt_gamepad_event_get_type, rt_gamepad_event_get_value, rt_gamepad_get_last_error, rt_gamepad_get_name, rt_gamepad_get_power_info, rt_gamepad_init, rt_gamepad_is_connected, rt_gamepad_poll_event, rt_gamepad_set_rumble, rt_gamepad_shutdown, rt_gamepad_stop_rumble, rt_gamepad_update
- `rt_hook` (14): rt_hook_add_breakpoint, rt_hook_continue, rt_hook_disable_debugging, rt_hook_enable_debugging, rt_hook_evaluate_condition, rt_hook_evaluate_expression, rt_hook_get_call_depth, rt_hook_get_stack_frames, rt_hook_get_variables, rt_hook_pause, rt_hook_remove_breakpoint, rt_hook_set_breakpoint_enabled, rt_hook_step, rt_hook_terminate
- `rt_ssh` (13): rt_ssh_auth_agent, rt_ssh_auth_password, rt_ssh_auth_pubkey, rt_ssh_channel_close, rt_ssh_channel_read, rt_ssh_channel_write, rt_ssh_connect, rt_ssh_disconnect, rt_ssh_exec, rt_ssh_get_banner, rt_ssh_is_authenticated, rt_ssh_set_timeout, rt_ssh_shell
- `rt_serial` (11): rt_serial_available, rt_serial_close, rt_serial_flush, rt_serial_open, rt_serial_read, rt_serial_set_baud, rt_serial_set_databits, rt_serial_set_parity, rt_serial_set_stopbits, rt_serial_set_timeout, rt_serial_write
- `rt_fork` (10): rt_fork_child_exit, rt_fork_child_setup, rt_fork_parent_peak_rss_bytes, rt_fork_parent_signaled, rt_fork_parent_stderr, rt_fork_parent_stdout, rt_fork_parent_system_cpu_micros, rt_fork_parent_timed_out, rt_fork_parent_user_cpu_micros, rt_fork_parent_wait
- `rt_sftp` (10): rt_sftp_download, rt_sftp_init, rt_sftp_mkdir, rt_sftp_readdir, rt_sftp_rename, rt_sftp_rmdir, rt_sftp_shutdown, rt_sftp_stat, rt_sftp_unlink, rt_sftp_upload
- `rt_hal` (8): rt_hal_sealed_hot_allocation_count_v1, rt_hal_sealed_hot_spawn_count_v1, rt_hal_sealed_invoke_v1, rt_hal_sealed_maintenance_shutdown_v1, rt_hal_sealed_prepare_v1, rt_hal_sealed_result_field_v1, rt_hal_sealed_sandbox_pid_v1, rt_hal_sealed_seal_v1
- `rt_tar` (8): rt_tar_add_data, rt_tar_add_file, rt_tar_close, rt_tar_create, rt_tar_extract, rt_tar_extract_file, rt_tar_list, rt_tar_open
- `rt_winit` (8): rt_winit_event_free, rt_winit_event_get_type, rt_winit_event_loop_free, rt_winit_event_loop_new, rt_winit_event_loop_poll_events, rt_winit_window_free, rt_winit_window_new, rt_winit_window_present_rgba
- `rt_zip` (8): rt_zip_add_data, rt_zip_add_file, rt_zip_close, rt_zip_create, rt_zip_extract, rt_zip_extract_file, rt_zip_list, rt_zip_open
- `rt_log` (7): rt_log_clear_scope_levels, rt_log_emit, rt_log_get_global_level, rt_log_get_scope_level, rt_log_is_enabled, rt_log_set_global_level, rt_log_set_scope_level
- `rt_dwarf` (6): rt_dwarf_addr_to_line, rt_dwarf_free, rt_dwarf_function_at, rt_dwarf_line_to_addr, rt_dwarf_load, rt_dwarf_locals_at
- `rt_mem` (6): rt_mem_attr_enabled, rt_mem_attr_report, rt_mem_read_i64, rt_mem_read_u8, rt_mem_write_i64, rt_mem_write_u8
- `rt_process` (6): rt_process_exists, rt_process_is_alive, rt_process_piped_exit_status_value, rt_process_read_stdout, rt_process_spawn_piped, rt_process_write_stdin
- `rt_ptrace` (6): rt_ptrace_continue, rt_ptrace_detach, rt_ptrace_get_registers, rt_ptrace_read_memory, rt_ptrace_single_step, rt_ptrace_write_memory
- `rt_coverage` (5): rt_coverage_clear, rt_coverage_dump_sdn, rt_coverage_free_sdn, rt_coverage_path_finalizer, rt_coverage_path_probe
- `rt_file` (5): rt_file_append_text, rt_file_list_dir, rt_file_modified_time, rt_file_read_text_at_checked, rt_file_read_text_rv
- `rt_sdl2` (5): rt_sdl2_get_display_bounds_h, rt_sdl2_get_display_bounds_w, rt_sdl2_get_display_usable_h, rt_sdl2_get_display_usable_w, rt_sdl2_init
- `rt_editor` (4): rt_editor_poll_simple_dap_stopped, rt_editor_spawn_simple_dap, rt_editor_start_simple_dap, rt_editor_wait_simple_dap_stopped
- `rt_gzip` (4): rt_gzip_compress, rt_gzip_compress_file, rt_gzip_decompress, rt_gzip_decompress_file
- `rt_cli` (3): rt_cli_args, rt_cli_run_file, rt_cli_run_tests
- `rt_fd` (3): rt_fd_close, rt_fd_read_until, rt_fd_write
- `rt_profiler` (3): rt_profiler_is_active, rt_profiler_record_call, rt_profiler_record_return
- `rt_stdin` (3): rt_stdin_read_chars_text, rt_stdin_read_line, rt_stdin_read_line_text
- `rt_stdout` (3): rt_stdout_flush, rt_stdout_write, rt_stdout_write_text
- `rt_term` (3): rt_term_enable_ansi, rt_term_poll, rt_term_read_timeout
- `rt_deflate` (2): rt_deflate_compress, rt_deflate_decompress
- `rt_mkdir` (2): rt_mkdir, rt_mkdir_p
- `rt_ptr` (2): rt_ptr_read_i32, rt_ptr_read_u8
- `rt_random` (2): rt_random_randint, rt_random_uniform
- `rt_targz` (2): rt_targz_create, rt_targz_extract
- `rt_terminal` (2): rt_terminal_disable_raw_mode, rt_terminal_enable_raw_mode
- `rt_time` (2): rt_time_monotonic_ns, rt_time_ms
- `rt_tls13` (2): rt_tls13_hkdf_expand_label, rt_tls13_hkdf_extract
- `rt_unix` (2): rt_unix_socket_connect, rt_unix_socket_connect_timeout
- `rt_call` (1): rt_call_ptr_0
- `rt_heap` (1): rt_heap_live_count_by_kind
- `rt_io` (1): rt_io_socket_send_nosigpipe
- `rt_package` (1): rt_package_chmod
- `rt_print` (1): rt_print_err
- `rt_shell` (1): rt_shell_exit_code
- `rt_sleep` (1): rt_sleep_ms
- `rt_string` (1): rt_string_bytes
- `rt_system` (1): rt_system
- `rt_ws` (1): rt_ws_mask_bytes

Related: `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` (its `rt_exit` half is covered here).
