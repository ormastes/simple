#!/usr/bin/env node
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const expectedRunId = process.env.SIMPLE_WEB_FONT_RUN_ID || '';
const expectedReceiptPath = process.env.SIMPLE_WEB_FONT_COMPOSITION_RECEIPT || '';

function clean(value) {
  if (value === undefined || value === null) return '';
  return String(value).replace(/[\r\n]/g, ' ');
}

function boolTrue(value) {
  return value === true;
}

function jsonIntegerText(value) {
  if (typeof value === 'number' && Number.isSafeInteger(value)) return String(value);
  return null;
}

function jsonNumberText(value) {
  if (typeof value === 'number' && Number.isFinite(value)) return String(value);
  return null;
}

function jsonIntegerAtLeast(value, required) {
  const text = jsonIntegerText(value);
  if (text === null) return false;
  return BigInt(text) >= BigInt(required);
}

function jsonDecimalGreaterThan(value, required) {
  const text = jsonNumberText(value);
  if (text === null) return false;
  return Number(text) > required;
}

function jsonDecimalAtLeast(value, required) {
  const text = jsonNumberText(value);
  if (text === null) return false;
  return Number(text) >= required;
}

function jsonDecimalAtMost(value, required) {
  const text = jsonNumberText(value);
  if (text === null) return false;
  return Number(text) <= required;
}

function sameJsonInteger(actual, expected) {
  const a = jsonIntegerText(actual);
  const e = jsonIntegerText(expected);
  if (a === null || e === null) return false;
  return BigInt(a) === BigInt(e);
}

function jsonIntegerTextOrBlank(value) {
  const text = jsonIntegerText(value);
  return text === null ? '' : text;
}

function jsonDecimalTextOrBlank(value) {
  const text = jsonNumberText(value);
  return text === null ? '' : text;
}

function jsonBoolTextOrBlank(value) {
  if (value === true) return 'true';
  if (value === false) return 'false';
  return '';
}

function row(key, value) {
  console.log(`${key}=${clean(value)}`);
}

const expectedEventSequence = [
  'host_wm_pointer:down',
  'window_cmd:focus',
  'window_gesture:drag_begin',
  'window_gesture:pointer_move',
  'host_wm_pointer:move',
  'window_gesture:pointer_up',
  'host_wm_pointer:up',
  'window_cmd:title_command',
  'window_cmd:maximize',
  'input_event:text_input',
  'input_event:pointer_down',
  'input_event:pointer_up',
];
const expectedProofSource = 'tools/web-render-backend/wm_event_check.js';
const expectedTarget = 'electron';
const expectedSurfaceId = 'wm-browser-event-routing';
const expectedFontText = 'WEB';
const expectedFontCompositionId = 'html-layout';
const expectedFontIdentity = 'sha256=2cb2adb378a8f574213e23df697050b83c54c27df465a2015552740b2769a081;axes=wght=400,wdth=100';
const maxEventTimingMs = 1000;
const expectedThemeSnapshot = 'src/lib/common/ui/generated/aetheric_dark_theme_snapshot.spl';

function envelopeFields(proofPath) {
  const fields = Object.create(null);
  for (const line of fs.readFileSync(proofPath, 'utf8').split(/\r?\n/).filter(Boolean)) {
    const index = line.indexOf('=');
    const key = line.slice(0, index);
    if (index <= 0 || Object.hasOwn(fields, key)) throw new Error('invalid evidence row');
    fields[key] = line.slice(index + 1);
  }
  return fields;
}

function productionEnvelopeArtifact(proof) {
  try {
    if (typeof proof.production_envelope_path !== 'string' || proof.production_envelope_path.trim() === '') {
      return { status: 'missing' };
    }
    const envelopePath = path.resolve(proof.production_envelope_path);
    const envelopeStat = fs.lstatSync(envelopePath);
    if (!envelopeStat.isFile() || envelopeStat.isSymbolicLink() || envelopeStat.nlink > 1) return { status: 'invalid-envelope' };
    const fields = envelopeFields(envelopePath);
    const snapshot = fs.readFileSync(expectedThemeSnapshot, 'utf8');
    const expectedManifest = (snapshot.match(/source_manifest_sha256: "([0-9a-f]{64})"/) || [])[1];
    const expectedMaterial = (snapshot.match(/material_sha256: "([0-9a-f]{64})"/) || [])[1];
    const htmlPath = path.resolve(fields.html_path || '');
    const htmlStat = fs.lstatSync(htmlPath);
    const htmlSha256 = htmlStat.isFile() && !htmlStat.isSymbolicLink() && htmlStat.nlink <= 1
      ? crypto.createHash('sha256').update(fs.readFileSync(htmlPath)).digest('hex')
      : '';
    const exact = [
      ['schema', 'aetheric-host-web-gui-v1'],
      ['status', 'pass'],
      ['producer', 'production-html-webir-drawir-electron'],
      ['theme_id', 'aetheric_dark'],
      ['theme_source_manifest_sha256', expectedManifest],
      ['theme_material_sha256', expectedMaterial],
      ['blur_or_tolerance_used', 'false'],
      ['synthetic_fixture', 'false'],
      ['raw_source_execution', 'false'],
      ['compatibility_renderer', 'false'],
    ].every(([key, value]) => fields[key] === value);
    const mirrored = [
      ['production_envelope_schema', 'schema'], ['production_envelope_producer', 'producer'],
      ['production_html_path', 'html_path'], ['production_html_sha256', 'html_sha256'],
      ['theme_id', 'theme_id'], ['theme_source_manifest_sha256', 'theme_source_manifest_sha256'],
      ['theme_material_sha256', 'theme_material_sha256'],
      ['production_post_action_semantic_state', 'post_action_semantic_state'],
      ['production_blur_or_tolerance_used', 'blur_or_tolerance_used'],
      ['production_synthetic_fixture', 'synthetic_fixture'],
      ['production_raw_source_execution', 'raw_source_execution'],
      ['production_compatibility_renderer', 'compatibility_renderer'],
      ['computed_window_background', 'computed_window_background'],
      ['computed_window_border_color', 'computed_window_border_color'],
      ['computed_window_border_radius', 'computed_window_border_radius'],
      ['computed_window_box_shadow', 'computed_window_box_shadow'],
      ['computed_titlebar_backdrop_filter', 'computed_titlebar_backdrop_filter'],
      ['computed_titlebar_webkit_backdrop_filter', 'computed_titlebar_webkit_backdrop_filter'],
      ['computed_inactive_border', 'computed_inactive_border'], ['computed_inactive_shadow', 'computed_inactive_shadow'],
      ['computed_active_border', 'computed_active_border'], ['computed_active_shadow', 'computed_active_shadow'],
    ].every(([proofKey, fieldKey]) => proof[proofKey] === fields[fieldKey] && proof[proofKey] !== '');
    if (!exact || !mirrored || !expectedManifest || !expectedMaterial ||
        !/^[0-9a-f]{64}$/.test(fields.html_sha256 || '') || fields.html_sha256 !== htmlSha256 ||
        fields.post_action_semantic_state !== 'text-mutated-and-focused') return { status: 'mismatch' };
    return { status: 'pass' };
  } catch (_err) {
    return { status: 'missing' };
  }
}

function proofSourceArtifact() {
  let stat;
  try {
    stat = fs.lstatSync(expectedProofSource);
  } catch (_err) {
    return { status: 'missing', size: '', actualSize: '' };
  }
  if (stat.isSymbolicLink()) return { status: 'symlink', size: '', actualSize: '' };
  if (!stat.isFile()) return { status: 'not-regular', size: '', actualSize: '' };
  if (stat.nlink > 1) return { status: 'hardlink', size: String(stat.size), actualSize: '' };
  if (stat.size <= 0) return { status: 'empty', size: '0', actualSize: '' };
  let bytes;
  try {
    bytes = fs.readFileSync(expectedProofSource);
  } catch (_err) {
    return { status: 'missing', size: '', actualSize: '' };
  }
  const actualSize = String(bytes.length);
  if (actualSize !== String(stat.size)) {
    return { status: 'size-mismatch', size: String(stat.size), actualSize };
  }
  const source = bytes.toString('utf8');
  if (
    !source.includes("surface_id: 'wm-browser-event-routing'") ||
    !source.includes("proof_source: 'tools/web-render-backend/wm_event_check.js'") ||
    !source.includes("out.event_sequence = window.__wmFrames.map(frameName)") ||
    !source.includes("out.input_to_paint_ms = inputToPaintMs") ||
    !source.includes('function loadProductionEnvelope(root)') ||
    !source.includes('data-aetheric-production-surface') ||
    !source.includes('process.sandboxed === true') ||
    !source.includes('app.getGPUFeatureStatus()') ||
    !source.includes("result.gpu_feature_status.gpu_compositing === 'enabled'") ||
    !source.includes("result.gpu_feature_status.webgl === 'enabled'") ||
    !source.includes('out.css_animation_motion_observed = animationMotionObserved') ||
    !source.includes('out.scroll_panel_event_count = scrollEventCount') ||
    !source.includes('finalAnimationCurrentTime > initialAnimationCurrentTime') ||
    !source.includes('finalAnimationOpacity !== initialAnimationOpacity') ||
    !source.includes("result.font_frame_path = framePath") ||
    !source.includes("result.font_frame_pixel_checksum = frameChecksum")
  ) {
    return { status: 'marker-missing', size: String(stat.size), actualSize };
  }
  return { status: 'pass', size: String(stat.size), actualSize };
}

function fontFrameArtifact(proof) {
  const artifactPath = proof.font_frame_path;
  if (typeof artifactPath !== 'string' || path.basename(artifactPath) !== 'wm-font-frame.bgra') {
    return { status: 'path', actualSize: '', checksum: '', nonBackground: '' };
  }
  let stat;
  try {
    stat = fs.lstatSync(artifactPath);
  } catch (_err) {
    return { status: 'missing', actualSize: '', checksum: '', nonBackground: '' };
  }
  if (stat.isSymbolicLink()) return { status: 'symlink', actualSize: '', checksum: '', nonBackground: '' };
  if (!stat.isFile()) return { status: 'not-regular', actualSize: '', checksum: '', nonBackground: '' };
  if (stat.nlink > 1) return { status: 'hardlink', actualSize: String(stat.size), checksum: '', nonBackground: '' };
  const bytes = fs.readFileSync(artifactPath);
  let checksum = 0;
  let nonBackground = 0;
  for (let i = 0; i + 3 < bytes.length; i += 4) {
    const b = bytes[i];
    const g = bytes[i + 1];
    const r = bytes[i + 2];
    const a = bytes[i + 3];
    checksum = (checksum + (b + 3 * g + 5 * r + 7 * a) * (i / 4 + 1)) % 2147483647;
    if (a !== 0 && (r !== 255 || g !== 255 || b !== 255)) nonBackground += 1;
  }
  const expectedBytes = Number(proof.font_frame_width) * Number(proof.font_frame_height) * 4;
  if (!Number.isSafeInteger(expectedBytes) || expectedBytes <= 0 || bytes.length !== expectedBytes) {
    return { status: 'size-mismatch', actualSize: String(bytes.length), checksum: String(checksum), nonBackground: String(nonBackground) };
  }
  return { status: 'pass', actualSize: String(bytes.length), checksum: String(checksum), nonBackground: String(nonBackground) };
}

function simpleCompositionArtifact(proof) {
  try {
    const receiptPath = path.resolve(proof.simple_composition_receipt_path || '');
    if (expectedReceiptPath && receiptPath !== path.resolve(expectedReceiptPath)) {
      return { status: 'receipt-path-mismatch', fields: {} };
    }
    const fields = envelopeFields(receiptPath);
    const artifactPath = path.resolve(fields.pixel_artifact_path || '');
    const artifactBytes = fs.readFileSync(artifactPath);
    const artifact = JSON.parse(artifactBytes.toString('utf8'));
    const checksum = artifact.pixels.reduce(
      (sum, pixel, index) => (sum + Number(pixel) * (index + 1)) % 2147483647, 0
    );
    const sha256 = crypto.createHash('sha256').update(artifactBytes).digest('hex');
    const valid =
      fields.schema === 'simple-web-font-composition-v1' &&
      fields.status === 'pass' &&
      /^[A-Za-z0-9._:-]+$/.test(expectedRunId) &&
      fields.run_id === expectedRunId &&
      fields.producer === 'pure-simple-html-webir-drawir-engine2d' &&
      fields.composition_id === expectedFontCompositionId &&
      fields.text === expectedFontText &&
      fields.font_identity === expectedFontIdentity &&
      artifact.producer === fields.producer &&
      artifact.format === 'argb-u32' &&
      artifact.width === Number(fields.viewport_width) &&
      artifact.height === Number(fields.viewport_height) &&
      artifact.pixels.length === Number(fields.pixel_count) &&
      checksum === Number(fields.pixel_checksum) &&
      artifactBytes.length === Number(fields.pixel_artifact_size_bytes) &&
      sha256 === fields.pixel_artifact_sha256 &&
      proof.simple_composition_run_id === expectedRunId &&
      proof.simple_composition_artifact_path === artifactPath &&
      sameJsonInteger(proof.simple_composition_pixel_count, Number(fields.pixel_count)) &&
      sameJsonInteger(proof.simple_composition_pixel_checksum, Number(fields.pixel_checksum)) &&
      sameJsonInteger(proof.simple_composition_artifact_size_bytes, artifactBytes.length) &&
      proof.simple_composition_artifact_sha256 === sha256;
    return { status: valid ? 'pass' : 'mismatch', fields };
  } catch (_err) {
    return { status: 'missing', fields: {} };
  }
}

function eventSequenceText(value) {
  if (!Array.isArray(value)) return '';
  return value.map(clean).join(',');
}

function sameEventSequence(value) {
  if (!Array.isArray(value) || value.length !== expectedEventSequence.length) return false;
  return expectedEventSequence.every((entry, index) => value[index] === entry);
}

function hasObservedAnimationMotion(proof) {
  const timeAdvanced =
    jsonNumberText(proof.css_animation_initial_current_time_ms) !== null &&
    jsonNumberText(proof.css_animation_final_current_time_ms) !== null &&
    proof.css_animation_final_current_time_ms > proof.css_animation_initial_current_time_ms;
  const opacityChanged =
    jsonNumberText(proof.css_animation_initial_opacity) !== null &&
    jsonNumberText(proof.css_animation_final_opacity) !== null &&
    proof.css_animation_final_opacity !== proof.css_animation_initial_opacity;
  return boolTrue(proof.css_animation_motion_observed) &&
    (timeAdvanced || opacityChanged);
}

if (process.argv[2] === '--self-check-motion') {
  const metadataOnly = {
    css_animation_initial_current_time_ms: 0,
    css_animation_final_current_time_ms: 0,
    css_animation_initial_opacity: 0.25,
    css_animation_final_opacity: 0.25,
    css_animation_motion_observed: true,
  };
  const currentMotion = {
    ...metadataOnly,
    css_animation_final_current_time_ms: 32,
  };
  if (hasObservedAnimationMotion(metadataOnly) ||
      !hasObservedAnimationMotion(currentMotion)) {
    process.exit(1);
  }
  console.log('wm_browser_event_routing_motion_self_check=pass');
  process.exit(0);
}

const jsonPath = process.argv[2];
if (!jsonPath) {
  row('wm_browser_event_routing_validation_status', 'fail');
  row('wm_browser_event_routing_validation_reason', 'usage-json-path');
  process.exit(1);
}

let jsonPathStat;
try {
  jsonPathStat = fs.lstatSync(jsonPath);
} catch (err) {
  row('wm_browser_event_routing_validation_status', 'fail');
  row('wm_browser_event_routing_validation_reason', 'missing-json');
  row('wm_browser_event_routing_validation_error', err && err.message ? err.message : err);
  row('wm_browser_event_routing_proof_symlink_status', 'unknown');
  row('wm_browser_event_routing_proof_hardlink_status', 'unknown');
  process.exit(1);
}

if (jsonPathStat.isSymbolicLink()) {
  row('wm_browser_event_routing_validation_status', 'fail');
  row('wm_browser_event_routing_validation_reason', 'proof-json-symlink');
  row('wm_browser_event_routing_proof_symlink_status', 'fail');
  row('wm_browser_event_routing_proof_hardlink_status', 'unknown');
  process.exit(1);
}

if (jsonPathStat.isFile() && jsonPathStat.nlink > 1) {
  row('wm_browser_event_routing_validation_status', 'fail');
  row('wm_browser_event_routing_validation_reason', 'proof-json-hardlink');
  row('wm_browser_event_routing_proof_symlink_status', 'pass');
  row('wm_browser_event_routing_proof_hardlink_status', 'fail');
  process.exit(1);
}

let proof;
try {
  proof = JSON.parse(fs.readFileSync(jsonPath, 'utf8'));
} catch (err) {
  row('wm_browser_event_routing_validation_status', 'fail');
  row('wm_browser_event_routing_validation_reason', 'invalid-json');
  row('wm_browser_event_routing_validation_error', err && err.message ? err.message : err);
  row('wm_browser_event_routing_proof_symlink_status', 'pass');
  row('wm_browser_event_routing_proof_hardlink_status', 'pass');
  process.exit(1);
}

const move = proof.move_payload || {};
const title = proof.title_payload || {};
const text = proof.text_payload || {};
const gpuFeatureStatus = proof.gpu_feature_status || {};
const proofSource = proofSourceArtifact();
const productionEnvelope = productionEnvelopeArtifact(proof);
const fontFrame = fontFrameArtifact(proof);
const simpleComposition = simpleCompositionArtifact(proof);
const proofSourceArtifactStatus =
  proofSource.status === 'pass' &&
  proofSource.size !== '' &&
  proofSource.actualSize !== '' &&
  proofSource.size === proofSource.actualSize
    ? 'pass'
    : 'fail';

const rows = {
  target: proof.target,
  surface_id: proof.surface_id,
  proof_source: proof.proof_source,
  proof_source_file_status: proofSource.status,
  proof_source_size_bytes: proofSource.size,
  proof_source_actual_size_bytes: proofSource.actualSize,
  proof_source_file_reason: proofSource.status,
  proof_source_artifact_status: proofSourceArtifactStatus,
  browser_engine: proof.browser_engine,
  electron_user_agent: proof.electron_user_agent,
  electron_process_version: proof.electron_process_version,
  chrome_process_version: proof.chrome_process_version,
  renderer_sandboxed: jsonBoolTextOrBlank(proof.renderer_sandboxed),
  gpu_compositing_status: gpuFeatureStatus.gpu_compositing,
  webgl_status: gpuFeatureStatus.webgl,
  production_envelope_schema: proof.production_envelope_schema,
  production_envelope_producer: proof.production_envelope_producer,
  production_envelope_path: proof.production_envelope_path,
  production_html_path: proof.production_html_path,
  production_html_sha256: proof.production_html_sha256,
  theme_id: proof.theme_id,
  theme_source_manifest_sha256: proof.theme_source_manifest_sha256,
  theme_material_sha256: proof.theme_material_sha256,
  production_post_action_semantic_state: proof.production_post_action_semantic_state,
  post_action_semantic_state: proof.post_action_semantic_state,
  production_blur_or_tolerance_used: proof.production_blur_or_tolerance_used,
  production_synthetic_fixture: proof.production_synthetic_fixture,
  production_raw_source_execution: proof.production_raw_source_execution,
  production_compatibility_renderer: proof.production_compatibility_renderer,
  production_envelope_artifact_status: productionEnvelope.status,
  computed_window_background: proof.computed_window_background,
  computed_window_border_color: proof.computed_window_border_color,
  computed_window_border_radius: proof.computed_window_border_radius,
  computed_window_box_shadow: proof.computed_window_box_shadow,
  computed_titlebar_backdrop_filter: proof.computed_titlebar_backdrop_filter,
  computed_titlebar_webkit_backdrop_filter: proof.computed_titlebar_webkit_backdrop_filter,
  computed_inactive_border: proof.computed_inactive_border,
  computed_inactive_shadow: proof.computed_inactive_shadow,
  computed_active_border: proof.computed_active_border,
  computed_active_shadow: proof.computed_active_shadow,
  ready: jsonBoolTextOrBlank(proof.ready),
  wm_found: jsonBoolTextOrBlank(proof.wm_found),
  window_cmd_count: jsonIntegerTextOrBlank(proof.window_cmd_count),
  input_event_count: jsonIntegerTextOrBlank(proof.input_event_count),
  focus_count: jsonIntegerTextOrBlank(proof.focus_count),
  move_count: jsonIntegerTextOrBlank(proof.move_count),
  maximize_count: jsonIntegerTextOrBlank(proof.maximize_count),
  title_command_count: jsonIntegerTextOrBlank(proof.title_command_count),
  text_input_count: jsonIntegerTextOrBlank(proof.text_input_count),
  pointer_down_count: jsonIntegerTextOrBlank(proof.pointer_down_count),
  pointer_up_count: jsonIntegerTextOrBlank(proof.pointer_up_count),
  scroll_panel_overflow_y: proof.scroll_panel_overflow_y,
  scroll_panel_client_height: jsonIntegerTextOrBlank(proof.scroll_panel_client_height),
  scroll_panel_scroll_height: jsonIntegerTextOrBlank(proof.scroll_panel_scroll_height),
  scroll_panel_before: jsonIntegerTextOrBlank(proof.scroll_panel_before),
  scroll_panel_after: jsonIntegerTextOrBlank(proof.scroll_panel_after),
  scroll_panel_event_count: jsonIntegerTextOrBlank(proof.scroll_panel_event_count),
  event_sequence: eventSequenceText(proof.event_sequence),
  performance_now_available: jsonBoolTextOrBlank(proof.performance_now_available),
  performance_now_delta_ms: jsonDecimalTextOrBlank(proof.performance_now_delta_ms),
  input_to_paint_ms: jsonDecimalTextOrBlank(proof.input_to_paint_ms),
  animation_frame_available: jsonBoolTextOrBlank(proof.animation_frame_available),
  animation_frame_count: jsonIntegerTextOrBlank(proof.animation_frame_count),
  css_animation_initial_opacity: jsonDecimalTextOrBlank(proof.css_animation_initial_opacity),
  css_animation_final_opacity: jsonDecimalTextOrBlank(proof.css_animation_final_opacity),
  css_animation_initial_current_time_ms: jsonDecimalTextOrBlank(proof.css_animation_initial_current_time_ms),
  css_animation_final_current_time_ms: jsonDecimalTextOrBlank(proof.css_animation_final_current_time_ms),
  css_animation_motion_observed: jsonBoolTextOrBlank(proof.css_animation_motion_observed),
  css_animation_probe: jsonBoolTextOrBlank(proof.css_animation_probe),
  title_text: proof.title_text,
  title_context_text: proof.title_context_text,
  traffic_button_count: jsonIntegerTextOrBlank(proof.traffic_button_count),
  title_input_tag: proof.title_input_tag,
  titlebar_height: proof.titlebar_height,
  titlebar_display: proof.titlebar_display,
  titlebar_cursor: proof.titlebar_cursor,
  titlebar_background: proof.titlebar_background,
  title_color: proof.title_color,
  title_font_weight: jsonIntegerTextOrBlank(proof.title_font_weight),
  title_input_min_width: proof.title_input_min_width,
  title_input_width: proof.title_input_width,
  title_input_width_px: jsonDecimalTextOrBlank(proof.title_input_width_px),
  title_input_height: proof.title_input_height,
  title_input_cursor: proof.title_input_cursor,
  title_input_background: proof.title_input_background,
  close_button_background: proof.close_button_background,
  minimize_button_background: proof.minimize_button_background,
  maximize_button_background: proof.maximize_button_background,
  expected_move_x: jsonIntegerTextOrBlank(proof.expected_move_x),
  expected_move_y: jsonIntegerTextOrBlank(proof.expected_move_y),
  move_payload_x: jsonIntegerTextOrBlank(move.x),
  move_payload_y: jsonIntegerTextOrBlank(move.y),
  move_payload_source: move.source,
  move_payload_window_id_hint: move.window_id_hint,
  title_command_text: title.command_text,
  text_input_text: text.event ? text.event.text : undefined,
  font_text: proof.font_text,
  font_composition_id: proof.font_composition_id,
  font_identity: proof.font_identity,
  font_family: proof.font_family,
  font_loaded: jsonBoolTextOrBlank(proof.font_loaded),
  font_frame_event_count: jsonIntegerTextOrBlank(proof.font_frame_event_count),
  font_frame_correlation_id: proof.font_frame_correlation_id,
  font_frame_path: proof.font_frame_path,
  font_frame_width: jsonIntegerTextOrBlank(proof.font_frame_width),
  font_frame_height: jsonIntegerTextOrBlank(proof.font_frame_height),
  font_frame_byte_count: jsonIntegerTextOrBlank(proof.font_frame_byte_count),
  font_frame_actual_size_bytes: fontFrame.actualSize,
  font_frame_pixel_checksum: jsonIntegerTextOrBlank(proof.font_frame_pixel_checksum),
  font_frame_validated_checksum: fontFrame.checksum,
  font_frame_nonbackground_pixels: jsonIntegerTextOrBlank(proof.font_frame_nonbackground_pixels),
  font_frame_validated_nonbackground_pixels: fontFrame.nonBackground,
  font_frame_artifact_status: fontFrame.status,
  simple_composition_receipt_path: proof.simple_composition_receipt_path,
  simple_composition_run_id: proof.simple_composition_run_id,
  simple_composition_artifact_path: proof.simple_composition_artifact_path,
  simple_composition_pixel_count: jsonIntegerTextOrBlank(proof.simple_composition_pixel_count),
  simple_composition_pixel_checksum: jsonIntegerTextOrBlank(proof.simple_composition_pixel_checksum),
  simple_composition_artifact_size_bytes: jsonIntegerTextOrBlank(proof.simple_composition_artifact_size_bytes),
  simple_composition_artifact_sha256: proof.simple_composition_artifact_sha256,
  simple_composition_artifact_status: simpleComposition.status,
};

let reason = 'pass';
if (!boolTrue(proof.pass)) {
  reason = 'probe-reported-fail';
} else if (proof.target !== expectedTarget || proof.surface_id !== expectedSurfaceId) {
  reason = 'event-routing-surface-identity-missing';
} else if (proof.proof_source !== expectedProofSource) {
  reason = 'event-routing-proof-source-missing';
} else if (proofSource.status !== 'pass') {
  reason = `event-routing-proof-source-${proofSource.status}`;
} else if (productionEnvelope.status !== 'pass') {
  reason = `event-routing-production-envelope-${productionEnvelope.status}`;
} else if (
  proof.browser_engine !== 'chromium' ||
  typeof proof.electron_user_agent !== 'string' ||
  !/Chrome\/[0-9]/.test(proof.electron_user_agent) ||
  !/Electron\/[0-9]/.test(proof.electron_user_agent) ||
  typeof proof.electron_process_version !== 'string' ||
  proof.electron_process_version !== '42.5.0' ||
  typeof proof.chrome_process_version !== 'string' ||
  !/^[0-9]+(?:\.[0-9]+)*$/.test(proof.chrome_process_version)
) {
  reason = 'event-routing-browser-runtime-missing';
} else if (!boolTrue(proof.renderer_sandboxed)) {
  reason = 'event-routing-renderer-sandbox-missing';
} else if (
  gpuFeatureStatus.gpu_compositing !== 'enabled' ||
  gpuFeatureStatus.webgl !== 'enabled'
) {
  reason = 'event-routing-gpu-runtime-missing';
} else if (simpleComposition.status !== 'pass') {
  reason = 'event-routing-simple-composition-artifact-invalid';
} else if (!boolTrue(proof.ready) || !boolTrue(proof.wm_found)) {
  reason = 'event-routing-ready-missing';
} else if (
  !sameJsonInteger(proof.window_cmd_count, 3) ||
  !sameJsonInteger(proof.input_event_count, 3) ||
  !jsonIntegerAtLeast(proof.focus_count, 1) ||
  !jsonIntegerAtLeast(proof.move_count, 1) ||
  !jsonIntegerAtLeast(proof.maximize_count, 1) ||
  !jsonIntegerAtLeast(proof.title_command_count, 1) ||
  !jsonIntegerAtLeast(proof.text_input_count, 1) ||
  !jsonIntegerAtLeast(proof.pointer_down_count, 1) ||
  !jsonIntegerAtLeast(proof.pointer_up_count, 1)
) {
  reason = 'event-routing-contract-missing';
} else if (
  proof.scroll_panel_overflow_y !== 'scroll' ||
  !jsonIntegerAtLeast(proof.scroll_panel_client_height, 1) ||
  !jsonIntegerAtLeast(proof.scroll_panel_scroll_height, Number(proof.scroll_panel_client_height) + 1) ||
  !sameJsonInteger(proof.scroll_panel_before, 0) ||
  !sameJsonInteger(proof.scroll_panel_after, 40) ||
  !jsonIntegerAtLeast(proof.scroll_panel_event_count, 1)
) {
  reason = 'event-routing-scroll-panel-contract-missing';
} else if (!sameEventSequence(proof.event_sequence)) {
  reason = 'event-routing-sequence-contract-missing';
} else if (
  !boolTrue(proof.performance_now_available) ||
  !jsonDecimalGreaterThan(proof.performance_now_delta_ms, 0) ||
  !jsonDecimalAtMost(proof.performance_now_delta_ms, maxEventTimingMs) ||
  !boolTrue(proof.animation_frame_available) ||
  !jsonIntegerAtLeast(proof.animation_frame_count, 2) ||
  !hasObservedAnimationMotion(proof) ||
  !boolTrue(proof.css_animation_probe)
) {
  reason = 'event-routing-performance-animation-contract-missing';
} else if (
  !jsonDecimalGreaterThan(proof.input_to_paint_ms, 0) ||
  !jsonDecimalAtMost(proof.input_to_paint_ms, maxEventTimingMs)
) {
  reason = 'event-routing-interaction-latency-contract-missing';
} else if (
  move.window_id_hint !== 'win1' ||
  move.source !== 'native_event' ||
  !sameJsonInteger(move.x, proof.expected_move_x) ||
  !sameJsonInteger(move.y, proof.expected_move_y) ||
  title.command_text !== '/tmp/project' ||
  !text.event ||
  text.event.text !== 'Hello Simple'
) {
  reason = 'event-routing-payload-contract-missing';
} else if (proof.post_action_semantic_state !== 'maximized-and-text-input') {
  reason = 'event-routing-post-action-contract-missing';
} else if (
  proof.font_text !== expectedFontText ||
  proof.font_composition_id !== expectedFontCompositionId ||
  proof.font_identity !== expectedFontIdentity ||
  typeof proof.font_family !== 'string' ||
  !proof.font_family.includes('SimplePinnedMono') ||
  !boolTrue(proof.font_loaded) ||
  !sameJsonInteger(proof.font_frame_event_count, proof.event_sequence.length) ||
  proof.font_frame_correlation_id !== [
    expectedSurfaceId,
    expectedRunId,
    expectedFontCompositionId,
    expectedFontIdentity,
    expectedFontText,
    proof.simple_composition_pixel_checksum,
    proof.event_sequence.length,
  ].join('|')
) {
  reason = 'event-routing-font-frame-correlation-missing';
} else if (
  fontFrame.status !== 'pass' ||
  !jsonIntegerAtLeast(proof.font_frame_width, 1) ||
  !jsonIntegerAtLeast(proof.font_frame_height, 1) ||
  jsonIntegerText(proof.font_frame_byte_count) !== fontFrame.actualSize ||
  jsonIntegerText(proof.font_frame_pixel_checksum) !== fontFrame.checksum ||
  jsonIntegerText(proof.font_frame_nonbackground_pixels) !== fontFrame.nonBackground ||
  !jsonIntegerAtLeast(proof.font_frame_pixel_checksum, 1) ||
  !jsonIntegerAtLeast(proof.font_frame_nonbackground_pixels, 1)
) {
  reason = 'event-routing-font-frame-artifact-invalid';
} else if (
  proof.title_text !== 'Terminal' ||
  proof.title_context_text !== 'terminal' ||
  !jsonIntegerAtLeast(proof.traffic_button_count, 3) ||
  proof.title_input_tag !== 'input' ||
  proof.titlebar_display !== 'flex' ||
  proof.titlebar_height === '' ||
  proof.titlebar_cursor === '' ||
  !jsonIntegerAtLeast(proof.title_font_weight, 1) ||
  !jsonDecimalGreaterThan(proof.title_input_width_px, 0) ||
  proof.title_input_height === '' ||
  proof.title_input_cursor !== 'text' ||
  proof.title_input_background === '' ||
  proof.close_button_background === '' ||
  proof.minimize_button_background === '' ||
  proof.maximize_button_background === ''
) {
  reason = 'event-routing-ui-contract-missing';
}

const status = reason === 'pass' ? 'pass' : 'fail';
row('wm_browser_event_routing_validation_status', status);
row('wm_browser_event_routing_validation_reason', reason);
row('wm_browser_event_routing_proof_symlink_status', 'pass');
row('wm_browser_event_routing_proof_hardlink_status', 'pass');
for (const [key, value] of Object.entries(rows)) {
  row(`wm_browser_event_routing_${key}`, value);
}
process.exit(status === 'pass' ? 0 : 1);
