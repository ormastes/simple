use std::env;
use std::fs;
use std::path::{Path, PathBuf};

fn runtime_include_line(var: &str, const_name: &str) -> String {
    println!("cargo:rerun-if-env-changed={}", var);
    match env::var(var) {
        Ok(path) if !path.trim().is_empty() => {
            let runtime_path = PathBuf::from(path.trim());
            println!("cargo:rerun-if-changed={}", runtime_path.display());
            format!(
                "pub const {}: Option<&'static [u8]> = Some(include_bytes!(r#\"{}\"#));\n",
                const_name,
                runtime_path.display()
            )
        }
        _ => format!("pub const {}: Option<&'static [u8]> = None;\n", const_name),
    }
}

// Emits the include for the UI source bundle tarball. Precedence:
//   1. SIMPLE_MOBILE_UI_BUNDLE env var (explicit path)
//   2. the default `ui_bundle.tar.gz` next to this build.rs, if it exists
//   3. None (keeps the crate compiling when no bundle is present)
fn ui_bundle_include_line(const_name: &str) -> String {
    println!("cargo:rerun-if-env-changed=SIMPLE_MOBILE_UI_BUNDLE");

    let bundle_path = match env::var("SIMPLE_MOBILE_UI_BUNDLE") {
        Ok(path) if !path.trim().is_empty() => Some(PathBuf::from(path.trim())),
        _ => {
            let default_path = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap_or_default())
                .join("ui_bundle.tar.gz");
            println!("cargo:rerun-if-changed={}", default_path.display());
            if default_path.exists() {
                Some(default_path)
            } else {
                None
            }
        }
    };

    match bundle_path {
        Some(path) => {
            println!("cargo:rerun-if-changed={}", path.display());
            format!(
                "pub const {}: Option<&'static [u8]> = Some(include_bytes!(r#\"{}\"#));\n",
                const_name,
                path.display()
            )
        }
        None => format!("pub const {}: Option<&'static [u8]> = None;\n", const_name),
    }
}

// Like runtime_include_line, but falls back to a sibling file when the env var
// is unset. iOS builds run cargo through Xcode, which sanitizes the environment
// so build.rs never sees SIMPLE_IOS_RUNTIME_* — embedding the runtime from a
// committed-path sibling file (gitignored) makes the runtime survive that.
fn runtime_include_line_with_file_default(
    var: &str,
    const_name: &str,
    default_filename: &str,
) -> String {
    println!("cargo:rerun-if-env-changed={}", var);
    let path = match env::var(var) {
        Ok(p) if !p.trim().is_empty() => Some(PathBuf::from(p.trim())),
        _ => {
            let default_path = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap_or_default())
                .join(default_filename);
            println!("cargo:rerun-if-changed={}", default_path.display());
            default_path.exists().then_some(default_path)
        }
    };
    match path {
        Some(p) => {
            println!("cargo:rerun-if-changed={}", p.display());
            format!(
                "pub const {}: Option<&'static [u8]> = Some(include_bytes!(r#\"{}\"#));\n",
                const_name,
                p.display()
            )
        }
        None => format!("pub const {}: Option<&'static [u8]> = None;\n", const_name),
    }
}

fn write_mobile_runtime_assets(out_dir: &Path) {
    let generated = [
        runtime_include_line("SIMPLE_ANDROID_RUNTIME_AARCH64", "ANDROID_RUNTIME_AARCH64"),
        runtime_include_line("SIMPLE_ANDROID_RUNTIME_X86_64", "ANDROID_RUNTIME_X86_64"),
        runtime_include_line("SIMPLE_ANDROID_RUNTIME_ARMV7", "ANDROID_RUNTIME_ARMV7"),
        runtime_include_line("SIMPLE_ANDROID_RUNTIME_I686", "ANDROID_RUNTIME_I686"),
        runtime_include_line("SIMPLE_IOS_RUNTIME_AARCH64", "IOS_RUNTIME_AARCH64"),
        runtime_include_line_with_file_default(
            "SIMPLE_IOS_RUNTIME_AARCH64_SIM",
            "IOS_RUNTIME_AARCH64_SIM",
            "ios_runtime_aarch64_sim.bin",
        ),
        runtime_include_line("SIMPLE_IOS_RUNTIME_X86_64_SIM", "IOS_RUNTIME_X86_64_SIM"),
        runtime_include_line("SIMPLE_MOBILE_ENTRY_SOURCE", "MOBILE_ENTRY_SOURCE"),
        runtime_include_line_with_file_default(
            "SIMPLE_MOBILE_PREBUILT_HTML",
            "MOBILE_PREBUILT_HTML",
            "mobile_app.html",
        ),
        ui_bundle_include_line("MOBILE_UI_BUNDLE"),
    ]
    .join("");

    let output_path = out_dir.join("mobile_runtime_assets.rs");
    fs::write(output_path, generated).expect("failed to write mobile runtime asset map");
}

fn copy_android_runtime_to_jni_libs(var: &str, abi: &str) {
    println!("cargo:rerun-if-env-changed={}", var);
    let Ok(path) = env::var(var) else {
        return;
    };
    if path.trim().is_empty() {
        return;
    }

    let runtime_path = PathBuf::from(path.trim());
    println!("cargo:rerun-if-changed={}", runtime_path.display());
    let target_dir = PathBuf::from("gen")
        .join("android")
        .join("app")
        .join("src")
        .join("main")
        .join("jniLibs")
        .join(abi);
    fs::create_dir_all(&target_dir).expect("failed to create Android jniLibs runtime dir");
    fs::copy(
        &runtime_path,
        target_dir.join("libsimple_mobile_runtime_exec.so"),
    )
    .expect("failed to copy Android Simple runtime into jniLibs");
}

fn copy_android_runtimes_to_jni_libs() {
    copy_android_runtime_to_jni_libs("SIMPLE_ANDROID_RUNTIME_AARCH64", "arm64-v8a");
    copy_android_runtime_to_jni_libs("SIMPLE_ANDROID_RUNTIME_X86_64", "x86_64");
    copy_android_runtime_to_jni_libs("SIMPLE_ANDROID_RUNTIME_ARMV7", "armeabi-v7a");
    copy_android_runtime_to_jni_libs("SIMPLE_ANDROID_RUNTIME_I686", "x86");
}

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in data {
        crc ^= b as u32;
        for _ in 0..8 {
            if (crc & 1) != 0 {
                crc = (crc >> 1) ^ 0xEDB8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    !crc
}

fn adler32(data: &[u8]) -> u32 {
    const MOD: u32 = 65521;
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for &b in data {
        s1 = (s1 + b as u32) % MOD;
        s2 = (s2 + s1) % MOD;
    }
    (s2 << 16) | s1
}

fn png_chunk(out: &mut Vec<u8>, chunk_type: &[u8; 4], data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(chunk_type);
    out.extend_from_slice(data);
    let mut crc_buf = Vec::with_capacity(4 + data.len());
    crc_buf.extend_from_slice(chunk_type);
    crc_buf.extend_from_slice(data);
    out.extend_from_slice(&crc32_ieee(&crc_buf).to_be_bytes());
}

fn zlib_stored(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len() + (raw.len() / 65535 + 1) * 5 + 6);
    out.push(0x78);
    out.push(0x01);
    let mut pos = 0usize;
    while pos < raw.len() {
        let len = (raw.len() - pos).min(65535);
        let is_last = pos + len >= raw.len();
        out.push(if is_last { 0x01 } else { 0x00 });
        let len16 = len as u16;
        out.extend_from_slice(&len16.to_le_bytes());
        out.extend_from_slice(&(!len16).to_le_bytes());
        out.extend_from_slice(&raw[pos..pos + len]);
        pos += len;
    }
    if raw.is_empty() {
        out.extend_from_slice(&[0x01, 0x00, 0x00, 0xFF, 0xFF]);
    }
    out.extend_from_slice(&adler32(raw).to_be_bytes());
    out
}

fn render_studio_icon_png(size: u32, opaque_rgb: bool) -> Vec<u8> {
    // Clean-room Studio Prism Azure plate (<= 14% vertical luminance delta) +
    // high-contrast geometric Simple S-bars (#F8FAFC) + cyan prism dot (#38BDF8).
    let bpp = if opaque_rgb { 3usize } else { 4usize };
    let stride = 1 + (size as usize) * bpp;
    let mut raw = vec![0u8; stride * (size as usize)];
    let s = size as f32;
    let rad = (0.225 * s).max(2.0);
    let half = 0.5 * s;

    for y in 0..size {
        let row_off = (y as usize) * stride;
        raw[row_off] = 0; // filter None
        let ny = (y as f32 + 0.5) / s; // 0..1
        // Top-lit 110deg vertical studio plate: #1A2D52 -> #111E38
        let base_r = (26.0 * (1.0 - ny) + 17.0 * ny) as u8;
        let base_g = (45.0 * (1.0 - ny) + 30.0 * ny) as u8;
        let base_b = (82.0 * (1.0 - ny) + 56.0 * ny) as u8;

        for x in 0..size {
            let nx = (x as f32 + 0.5) / s;
            let px = row_off + 1 + (x as usize) * bpp;

            let mut r = base_r;
            let mut g = base_g;
            let mut b = base_b;
            let mut a = 255u8;

            if !opaque_rgb {
                // Continuous G2 superellipse SDF (n = 4.2) across corners & edges.
                let inset = 1.0f32;
                let inner_half = (half - inset).max(1.0);
                let eff_rad = rad.min(inner_half);
                let dx = ((x as f32 + 0.5) - half).abs() - (inner_half - eff_rad);
                let dy = ((y as f32 + 0.5) - half).abs() - (inner_half - eff_rad);
                let sdf = if dx > 0.0 && dy > 0.0 {
                    let qx = (dx / eff_rad).powf(4.2);
                    let qy = (dy / eff_rad).powf(4.2);
                    ((qx + qy).powf(1.0 / 4.2) - 1.0) * eff_rad
                } else {
                    dx.max(dy) - eff_rad
                };
                if sdf > 0.625 {
                    a = 0;
                } else if sdf > -0.625 {
                    let cov = ((0.625 - sdf) / 1.25).clamp(0.0, 1.0);
                    a = (cov * 255.0) as u8;
                }
            }

            // 1px top specular catchlight rim inside upper edge.
            if y == 1 && nx > 0.18 && nx < 0.82 && a > 0 {
                r = r.saturating_add(36);
                g = g.saturating_add(44);
                b = b.saturating_add(58);
            }

            // High-contrast geometric Simple emblem inside 82% safe area:
            // Three layered horizontal prism bars forming a clean stylized 'S'
            // plus a Sky-Cyan accent prism node.
            let in_top_bar = ny >= 0.25 && ny <= 0.35 && nx >= 0.26 && nx <= 0.74;
            let in_mid_bar = ny >= 0.45 && ny <= 0.55 && nx >= 0.26 && nx <= 0.74;
            let in_bot_bar = ny >= 0.65 && ny <= 0.75 && nx >= 0.26 && nx <= 0.74;
            let in_left_stem = nx >= 0.26 && nx <= 0.37 && ny >= 0.25 && ny <= 0.55;
            let in_right_stem = nx >= 0.63 && nx <= 0.74 && ny >= 0.45 && ny <= 0.75;
            let in_accent = nx >= 0.64 && nx <= 0.74 && ny >= 0.25 && ny <= 0.35;

            if in_accent {
                r = 56;
                g = 189;
                b = 248;
            } else if in_top_bar || in_mid_bar || in_bot_bar || in_left_stem || in_right_stem {
                r = 248;
                g = 250;
                b = 252;
            }

            if opaque_rgb {
                raw[px] = r;
                raw[px + 1] = g;
                raw[px + 2] = b;
            } else {
                raw[px] = r;
                raw[px + 1] = g;
                raw[px + 2] = b;
                raw[px + 3] = a;
            }
        }
    }

    let mut png = Vec::new();
    png.extend_from_slice(&[137, 80, 78, 71, 13, 10, 26, 10]);
    let mut ihdr = Vec::with_capacity(13);
    ihdr.extend_from_slice(&size.to_be_bytes());
    ihdr.extend_from_slice(&size.to_be_bytes());
    ihdr.push(8); // bit depth
    ihdr.push(if opaque_rgb { 2 } else { 6 }); // RGB or RGBA
    ihdr.push(0); // compression
    ihdr.push(0); // filter
    ihdr.push(0); // interlace
    png_chunk(&mut png, b"IHDR", &ihdr);
    let compressed = zlib_stored(&raw);
    png_chunk(&mut png, b"IDAT", &compressed);
    png_chunk(&mut png, b"IEND", &[]);
    png
}

fn ensure_png_icon(path: &Path, size: u32, opaque_rgb: bool) {
    if path.exists() {
        return;
    }
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let bytes = render_studio_icon_png(size, opaque_rgb);
    fs::write(path, bytes).expect("failed to write generated Tauri/iOS icon PNG");
}

fn ensure_required_icons() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap_or_default());
    // Desktop / Tauri bundle icons referenced by tauri.conf.json (RGBA).
    let desktop_icons: [(&str, u32); 4] = [
        ("icons/32x32.png", 32),
        ("icons/128x128.png", 128),
        ("icons/128x128@2x.png", 256),
        ("icons/icon.png", 512),
    ];
    for (rel, sz) in desktop_icons {
        ensure_png_icon(&manifest_dir.join(rel), sz, false);
    }

    // iOS iPhone + iPad + App Store marketing icons referenced by AppIcon.appiconset/Contents.json.
    // Apple requires opaque RGB PNGs (no alpha channel) for iOS app icons.
    let ios_icon_dir = manifest_dir.join("gen/apple/Assets.xcassets/AppIcon.appiconset");
    if ios_icon_dir.exists() {
        let ios_icons: [(&str, u32); 18] = [
            ("AppIcon-20x20@1x.png", 20),
            ("AppIcon-20x20@2x.png", 40),
            ("AppIcon-20x20@2x-1.png", 40),
            ("AppIcon-20x20@3x.png", 60),
            ("AppIcon-29x29@1x.png", 29),
            ("AppIcon-29x29@2x.png", 58),
            ("AppIcon-29x29@2x-1.png", 58),
            ("AppIcon-29x29@3x.png", 87),
            ("AppIcon-40x40@1x.png", 40),
            ("AppIcon-40x40@2x.png", 80),
            ("AppIcon-40x40@2x-1.png", 80),
            ("AppIcon-40x40@3x.png", 120),
            ("AppIcon-60x60@2x.png", 120),
            ("AppIcon-60x60@3x.png", 180),
            ("AppIcon-76x76@1x.png", 76),
            ("AppIcon-76x76@2x.png", 152),
            ("AppIcon-83.5x83.5@2x.png", 167),
            ("AppIcon-512@2x.png", 1024),
        ];
        for (name, sz) in ios_icons {
            ensure_png_icon(&ios_icon_dir.join(name), sz, true);
        }
    }
}

fn main() {
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR missing"));
    write_mobile_runtime_assets(&out_dir);
    copy_android_runtimes_to_jni_libs();
    ensure_required_icons();
    tauri_build::build();
}
