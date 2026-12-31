use std::env;

fn main() {
    let mut build = cc::Build::new();

    let version = if env::var("CARGO_FEATURE_V3").is_ok() {
        "v3"
    } else {
        "v2"
    };

    build.include(format!("c_src/mimalloc/{version}/include"));
    build.include(format!("c_src/mimalloc/{version}/src"));
    build.file(format!("c_src/mimalloc/{version}/src/static.c"));

    let target_os = env::var("CARGO_CFG_TARGET_OS").expect("target_os not defined!");
    let target_family = env::var("CARGO_CFG_TARGET_FAMILY").expect("target_family not defined!");
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").expect("target_arch not defined!");

    if target_family != "windows" {
        build.flag("-Wno-error=date-time");
    }

    if env::var_os("CARGO_FEATURE_OVERRIDE").is_some() {
        // Overriding malloc is only available on windows in shared mode, but we
        // only ever build a static lib.
        if target_family != "windows" {
            build.define("MI_MALLOC_OVERRIDE", None);
        }
    }

    if env::var_os("CARGO_FEATURE_SECURE").is_some() {
        build.define("MI_SECURE", "4");
    }

    let dynamic_tls = env::var("CARGO_FEATURE_LOCAL_DYNAMIC_TLS").is_ok();

    if target_family == "unix" && target_os != "haiku" {
        if dynamic_tls {
            build.flag_if_supported("-ftls-model=local-dynamic");
        } else {
            build.flag_if_supported("-ftls-model=initial-exec");
        }
    }

    if (target_os == "linux" || target_os == "android")
        && env::var_os("CARGO_FEATURE_NO_THP").is_some()
    {
        build.define("MI_NO_THP", "1");
    }

    // Local change: mimalloc's Linux default (2) madvises its 1 GiB arena with
    // MADV_HUGEPAGE, so every first touch of a 2 MiB region takes a transparent
    // huge page fault. On a loaded host that turned a 6 ms `simple x.smf` start
    // into a 60 ms-CPU one (measured 2026-12-03). 0 keeps 4 KiB pages; opt back
    // in at run time with MIMALLOC_ALLOW_LARGE_OS_PAGES=2.
    if target_os == "linux" {
        build.define("MI_DEFAULT_ALLOW_LARGE_OS_PAGES", "0");
    }

    // Local change: no `mi_heap_collect` when the process exits. The memory goes
    // back to the OS anyway, and the collect races with a thread that is ending
    // at that moment (`_mi_thread_done`): both work on the same pages.
    build.define("MI_SKIP_COLLECT_ON_EXIT", None);

    if env::var_os("CARGO_FEATURE_DEBUG").is_some()
        || (env::var_os("CARGO_FEATURE_DEBUG_IN_DEBUG").is_some() && cfg!(debug_assertions))
    {
        build.define("MI_DEBUG", "3");
        build.define("MI_SHOW_ERRORS", "1");
    } else {
        // Remove heavy debug assertions etc
        build.define("MI_DEBUG", "0");
    }

    // clang/mingw ignores the MSVC-only `#pragma const_seg(".CRT$XLB")` used to
    // register mimalloc's thread-exit hook, so per-thread heaps leak. Use FLS
    // (FlsAlloc destructor callback) instead.
    if target_os == "windows" && env::var("CARGO_CFG_TARGET_ENV").map_or(true, |e| e != "msvc") {
        build.define("MI_WIN_USE_FLS", None);
    }

    if build.get_compiler().is_like_msvc() {
        build.cpp(true);
    }

    build.compile("mimalloc");

    // on armv6 we need to link with libatomic
    if target_os == "linux" && target_arch == "arm" {
        // Embrace the atomic capability library across various platforms.
        // For instance, on certain platforms, llvm has relocated the atomic of the arm32 architecture to libclang_rt.builtins.a
        // while some use libatomic.a, and others use libatomic_ops.a.
        let atomic_name = env::var("DEP_ATOMIC").unwrap_or("atomic".to_owned());
        println!("cargo:rustc-link-lib={}", atomic_name);
    }

    // Link with libs needed on Windows
    if target_os == "windows" {
        // https://github.com/microsoft/mimalloc/blob/af21001f7a65eafb8fb16460b018ebf9d75e2ad8/CMakeLists.txt#L487
        let libs = ["psapi", "shell32", "user32", "advapi32", "bcrypt"];

        for lib in libs {
            println!("cargo:rustc-link-lib={}", lib);
        }
    }
}
