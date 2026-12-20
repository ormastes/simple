# Architecture — Studio Web, GUI, Media & Assets (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138cd9d5e224712c0f5d9b5a31bf112` (`d76bcb30f138`)  
**Style:** MDSOC (Multi-Dimensional Separation of Concerns) + Carbon Versioned Library Packs (`config/build/carbon_lib_packs.sdn`)

---

## 1. MDSOC & Carbon Library Pack Boundaries

```mermaid
flowchart TB
    subgraph PACK_COMMON["simple_common (v2.9.0, abi 2.9, deps: none)"]
        CI["common.image\nimage_info, image_decode,\ngif_decode, jxl_modular,\nImageDecodeRequest/Result"]
        CU["common.ui\napp_icon_registry (60 apps, 216 actions, 26 aliases, 66 holds),\nstudio_chrome_v2, liquid_glass_optical,\nwm_theme_css, theme_html"]
        CA["common.animation\nspring (DHO C^1 retarget)"]
    end

    subgraph PACK_NOGC["simple_nogc_sync_mut (v1.41.0, abi 1.41)"]
        NU["nogc_sync_mut.ui\nstudio_icon_renderer (Engine2D),\nstudio_chrome_primitives"]
        NG["nogc_sync_mut.compression.gzip\nGzipPackageStreamV1"]
    end

    subgraph PACK_GC["simple_gc_async_mut (v2.2.0, abi 2.2)"]
        GE["gc_async_mut.gpu\nengine2d, Vulkan SPIR-V, CUDA, Metal MSL"]
        GW["gc_async_mut.web\nbrowser_session_loading (_store_image_response)"]
    end

    subgraph APPS["Application Layer (src/app/*)"]
        AB["app.browser\ninteractive_shell (BrowserChromeLayout),\nrender_lane, vulkan_direct_present_lane"]
        AL["app.liquid_showcase\ntheme_scale_matrix"]
        AP["app.pkg / app.spm\narchive_descriptor, registry_install_cli"]
        AT["app.ui.tui / app.ui.render"]
    end

    CI --> GW
    CI --> NU
    CU --> NU
    CU --> AL
    CU --> AT
    CA --> CU
    NU --> AL
    GE --> NU
    GE --> AB
    GW --> AB
    NG --> AP
```

### 1.1 Pack Ownership & DAG Invariants (`build-carbon-libs.shs --check-versions`)
- **`simple_common` (`src/lib/common`, deps: `none`):**
  - Must remain **100% freestanding** (zero OS, filesystem, environment, network, or GPU-driver FFI imports).
  - Owns `image_info.spl`, `image_decode.spl`, `gif_decode.spl`, pure-Simple JPEG XL codestream/Modular scalar+SIMD decoders, `ImageDecodeRequest`/`ImageDecodeResult`/`ImageExecutionReceipt`, `app_icon_registry.spl` (60 apps + 216 actions + 26 Batch-3 aliases + 66 trademark rights-holds), `icon_pack_manifest.spl`, `wm_theme_css.spl`, and `theme_html/*`.
- **`simple_nogc_sync_mut` (`src/lib/nogc_sync_mut`, deps: `simple_common + simple_nogc_sync_immut + simple_nogc_async_mut`):**
  - Owns `studio_icon_renderer.spl` (Engine2D multi-scale vector/texture rendering), `studio_chrome_primitives.spl`, and `GzipPackageStreamV1` (`simple-spk-archive/1` tar+gzip streaming).
- **`simple_gc_async_mut` (`src/lib/gc_async_mut`, deps: `simple_common + simple_gc_async_immut`):**
  - Owns `engine2d` / Vulkan SPIR-V / CUDA / Metal MSL compute providers and `browser_session_loading.spl`.
  - **Strict ABI discipline:** Never introduce back-edges from `simple_common` into `simple_nogc_sync_mut` or `simple_gc_async_mut`; any public interface change in `src/lib/` requires bumping the corresponding `semver` and `abi_minor`/`abi_major` in `config/build/carbon_lib_packs.sdn`.

---

## 2. Unified Media Codec & Browser 4-Tier GPU Provenance

1. **Codec Execution Modes (`ImageExecutionMode`):**
   - `PureSimpleScalar`: Deterministic reference CPU path.
   - `PureSimpleSimd`: CPU SIMD (`SSE2`/`AVX2`/`AVX-512`, `NEON`/`SVE`, `RVV`) with verified effective ISA receipt.
   - `HybridGpu`: Explicit split ownership (e.g., CPU entropy/ICC + GPU reconstruction) with stage/transfer accounting.
   - `FullGpuDecode`: Device-resident compressed-input-to-texture decode (`Vulkan` SPIR-V, `CUDA` Driver/Graphs + Vulkan external-memory interop, `Metal` MSL) with **zero routine CPU pixel readback**.
2. **Browser Presentation Provenance (`render_lane.spl` & `vulkan_direct_present_lane.spl`):**
   - `software` (`BROWSER_GPU_TIER_SOFTWARE`) — 0 GPU release credit
   - `cpu_paint_vulkan_present` (`BROWSER_GPU_TIER_CPU_UPLOAD`) — 0 GPU release credit
   - `gpu_paint_diag_readback` (`BROWSER_GPU_TIER_GPU_READBACK`) — correctness oracle only
   - `gpu_paint_direct_present` (`BROWSER_GPU_TIER_GPU_DIRECT`) — hardware Vulkan/Metal device, retained glyph/icon atlases, zero routine full-frame readback (`readback_bytes == 0`, `present_mode == "device-retained"`).
3. **Frame-Binding & Stale Cancellation:**
   - Image decode leases bind to `(navigation_id, document_revision, layout_epoch, theme_generation, device_generation)`. Stale decodes cancel cleanly and release reservations without disturbing the last valid presented frame.

---

## 3. Repository Split & Offline SPM Asset Distribution

- **`ormastes/simple`:** Owns all codec, Engine2D, UI/TUI/browser code, canonical icon/action IDs, built-in procedural fallback icons, and `<= 25` deterministic M0 fixtures to stay well within `scripts/check/check-tree-size-push.shs` (`CFG_TOL_PERMILLE = 15`).
- **Publisher Repositories (`ormastes/simple-studio-icons`, `ormastes/simple-ui-assets`, `ormastes/simple_registry`):** Own editable SVG/vector masters, JXL/GIF/PNG variants, wallpapers, attribution, and signed `simple-spk-archive/1` (`tar` + `gzip`) registry packages (`@ormastes/studio-icons`, `@ormastes/ui-assets`).
- **Offline-First Activation:** Clean offline installs resolve built-in procedural vectors at 100% essential-cohort coverage; installed packs activate atomically via `app.pkg` generation directories with SHA-256 verification and instant rollback on manifest failure.
