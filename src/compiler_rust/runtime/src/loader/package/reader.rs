//! Package reader for loading SPK packages.

use std::fs::File;
use std::io::{Cursor, Read, Seek, SeekFrom};
use std::path::Path;

use simple_common::Target;
use simple_simd::{active_simd_tier, SimdTier};

use super::format::*;
use super::simd_metadata::{runtime_variant_matches, select_best_runtime_variant, RuntimeVariantResource, VariantMetadata};
use super::writer::PackageError;

/// Loaded package information.
#[derive(Debug)]
pub struct LoadedPackage {
    /// Package trailer with section offsets
    pub trailer: PackageTrailer,
    /// Settlement data (SSMF bytes)
    pub settlement_data: Vec<u8>,
    /// Manifest section
    pub manifest: Option<ManifestSection>,
    /// Extracted resources
    pub resources: Vec<ResourceEntry>,
}

impl LoadedPackage {
    pub fn variant_metadata(&self) -> VariantMetadata {
        self.manifest
            .as_ref()
            .map(ManifestSection::variant_metadata)
            .unwrap_or_default()
    }

    pub fn validate_variant(&self, target_triple: Option<&str>, simd_tier: SimdTier) -> Result<(), PackageError> {
        self.variant_metadata()
            .validate_host(target_triple, simd_tier)
            .map_err(PackageError::IncompatibleVariant)
    }

    pub fn validate_host_variant(&self) -> Result<(), PackageError> {
        self.validate_variant(Some(Target::host().triple_str()), active_simd_tier())
    }

    pub fn select_runtime_variant_resource(
        &self,
        target_triple: &str,
        simd_tier: SimdTier,
    ) -> Option<&RuntimeVariantResource> {
        let manifest = self.manifest.as_ref()?;
        select_best_runtime_variant(&manifest.runtime_variants, target_triple, simd_tier)
    }

    pub fn select_embedded_runtime_resource(&self, target_triple: &str, simd_tier: SimdTier) -> Option<&ResourceEntry> {
        let manifest = self.manifest.as_ref()?;
        for fallback in simd_tier.compatible_fallbacks() {
            let fallback = fallback.best_available_implementation();
            for variant in manifest
                .runtime_variants
                .iter()
                .filter(|variant| runtime_variant_matches(variant, target_triple, fallback))
            {
                if let Some(resource) = self
                    .resources
                    .iter()
                    .find(|resource| resource.path == variant.resource_path)
                {
                    return Some(resource);
                }
            }
        }
        None
    }

    pub fn select_host_embedded_runtime_resource(&self) -> Option<&ResourceEntry> {
        self.select_embedded_runtime_resource(Target::host().triple_str(), active_simd_tier())
    }
}

/// Package reader for loading SPK packages.
pub struct PackageReader;

impl PackageReader {
    /// Create a new package reader.
    pub fn new() -> Self {
        Self
    }

    /// Load a package from a file.
    pub fn load<P: AsRef<Path>>(&self, path: P) -> Result<LoadedPackage, PackageError> {
        let mut file = File::open(path)?;
        self.load_from_reader(&mut file)
    }

    /// Load a package from a byte slice.
    pub fn load_from_bytes(&self, bytes: &[u8]) -> Result<LoadedPackage, PackageError> {
        let mut cursor = Cursor::new(bytes);
        self.load_from_reader(&mut cursor)
    }

    pub fn load_host_compatible<P: AsRef<Path>>(&self, path: P) -> Result<LoadedPackage, PackageError> {
        let package = self.load(path)?;
        package.validate_host_variant()?;
        Ok(package)
    }

    pub fn load_host_compatible_from_bytes(&self, bytes: &[u8]) -> Result<LoadedPackage, PackageError> {
        let package = self.load_from_bytes(bytes)?;
        package.validate_host_variant()?;
        Ok(package)
    }

    /// Load a package from any seekable reader.
    pub fn load_from_reader<R: Read + Seek>(&self, reader: &mut R) -> Result<LoadedPackage, PackageError> {
        // Read trailer from end
        let trailer = PackageTrailer::read_from(reader)?;

        // Read settlement
        reader.seek(SeekFrom::Start(trailer.settlement_offset))?;
        let mut settlement_data = vec![0u8; trailer.settlement_size as usize];
        reader.read_exact(&mut settlement_data)?;

        // Verify settlement checksum
        if crc32(&settlement_data) != trailer.settlement_checksum {
            return Err(PackageError::InvalidSettlement);
        }

        // Read manifest if present
        let manifest = if trailer.has_manifest() && trailer.manifest_size > 0 {
            reader.seek(SeekFrom::Start(trailer.manifest_offset))?;
            let mut manifest_data = vec![0u8; trailer.manifest_size as usize];
            reader.read_exact(&mut manifest_data)?;
            Some(
                ManifestSection::from_bytes(&manifest_data)
                    .ok_or_else(|| PackageError::CompressionError("Invalid manifest section".to_string()))?,
            )
        } else {
            None
        };

        // Read resources if present
        let resources = if trailer.has_resources() && trailer.resources_size > 0 {
            reader.seek(SeekFrom::Start(trailer.resources_offset))?;
            let mut resources_data = vec![0u8; trailer.resources_size as usize];
            reader.read_exact(&mut resources_data)?;

            // Verify resources checksum
            if crc32(&resources_data) != trailer.resources_checksum {
                return Err(PackageError::CompressionError(
                    "Resources checksum mismatch".to_string(),
                ));
            }

            if trailer.resources_compressed() {
                self.decompress_resources(&resources_data)?
            } else {
                self.unpack_resources(&resources_data)?
            }
        } else {
            Vec::new()
        };

        Ok(LoadedPackage {
            trailer,
            settlement_data,
            manifest,
            resources,
        })
    }

    /// Load only the trailer (for quick inspection).
    pub fn load_trailer<P: AsRef<Path>>(&self, path: P) -> Result<PackageTrailer, PackageError> {
        let mut file = File::open(path)?;
        Ok(PackageTrailer::read_from(&mut file)?)
    }

    /// Load only the manifest (without loading full package).
    pub fn load_manifest<P: AsRef<Path>>(&self, path: P) -> Result<Option<ManifestSection>, PackageError> {
        let mut file = File::open(path)?;
        let trailer = PackageTrailer::read_from(&mut file)?;

        if !trailer.has_manifest() || trailer.manifest_size == 0 {
            return Ok(None);
        }

        file.seek(SeekFrom::Start(trailer.manifest_offset))?;
        let mut manifest_data = vec![0u8; trailer.manifest_size as usize];
        file.read_exact(&mut manifest_data)?;

        ManifestSection::from_bytes(&manifest_data)
            .map(Some)
            .ok_or_else(|| PackageError::CompressionError("Invalid manifest section".to_string()))
    }

    /// Helper to read path from binary data
    fn read_path(data: &[u8], offset: &mut usize) -> Option<String> {
        if *offset + 2 > data.len() {
            return None;
        }
        let path_len = u16::from_le_bytes(data[*offset..*offset + 2].try_into().unwrap()) as usize;
        *offset += 2;

        if *offset + path_len > data.len() {
            return None;
        }
        let path = String::from_utf8_lossy(&data[*offset..*offset + path_len]).to_string();
        *offset += path_len;
        Some(path)
    }

    /// Read resource header (path and count)
    fn read_resource_header(data: &[u8], offset: &mut usize) -> Result<(usize, String), ()> {
        // Read path
        let path = match Self::read_path(data, offset) {
            Some(p) => p,
            None => return Err(()),
        };
        Ok((0, path))
    }

    /// Helper to read resource count and initialize parser
    fn init_resource_parser(data: &[u8]) -> Option<(Vec<ResourceEntry>, usize, usize)> {
        if data.len() < 4 {
            return None;
        }

        let resources = Vec::new();
        let offset = 0;

        // Read resource count
        let count = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
        let offset = offset + 4;

        Some((resources, offset, count))
    }

    /// Helper to read resource path and advance offset
    fn read_resource_path(data: &[u8], offset: &mut usize) -> Option<String> {
        let (_, path) = Self::read_resource_header(data, offset).ok()?;
        Some(path)
    }

    /// Unpack resources without decompression.
    fn unpack_resources(&self, data: &[u8]) -> Result<Vec<ResourceEntry>, PackageError> {
        let (mut resources, mut offset, count) = match Self::init_resource_parser(data) {
            Some(result) => result,
            None => return Ok(Vec::new()),
        };

        for _ in 0..count {
            // Read path
            let path = match Self::read_resource_path(data, &mut offset) {
                Some(p) => p,
                None => break,
            };

            // Read data
            if offset + 4 > data.len() {
                break;
            }
            let data_len = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
            offset += 4;

            if offset + data_len > data.len() {
                break;
            }
            let res_data = data[offset..offset + data_len].to_vec();
            offset += data_len;

            // Read checksum
            if offset + 4 > data.len() {
                break;
            }
            let checksum = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap());
            offset += 4;

            resources.push(ResourceEntry {
                path,
                data: res_data.clone(),
                uncompressed_size: res_data.len() as u32,
                checksum,
            });
        }

        Ok(resources)
    }

    /// Decompress resources.
    fn decompress_resources(&self, data: &[u8]) -> Result<Vec<ResourceEntry>, PackageError> {
        let (mut resources, mut offset, count) = match Self::init_resource_parser(data) {
            Some(result) => result,
            None => return Ok(Vec::new()),
        };

        for _ in 0..count {
            // Read path
            let path = match Self::read_resource_path(data, &mut offset) {
                Some(p) => p,
                None => break,
            };

            // Read compressed and uncompressed sizes
            if offset + 8 > data.len() {
                break;
            }
            let compressed_len = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
            offset += 4;
            let uncompressed_size = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap());
            offset += 4;

            // Read compressed data
            if offset + compressed_len > data.len() {
                break;
            }
            let compressed_data = &data[offset..offset + compressed_len];
            offset += compressed_len;

            // Decompress
            let decompressed = self.simple_decompress(compressed_data, uncompressed_size as usize)?;

            // Read checksum
            if offset + 4 > data.len() {
                break;
            }
            let checksum = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap());
            offset += 4;

            // Verify checksum
            if crc32(&decompressed) != checksum {
                return Err(PackageError::CompressionError(format!(
                    "Checksum mismatch for resource: {}",
                    path
                )));
            }

            resources.push(ResourceEntry {
                path,
                data: decompressed,
                uncompressed_size,
                checksum,
            });
        }

        Ok(resources)
    }

    /// Simple decompression (inverse of simple_compress).
    fn simple_decompress(&self, data: &[u8], expected_size: usize) -> Result<Vec<u8>, PackageError> {
        if data.is_empty() {
            return Ok(Vec::new());
        }

        // Check for uncompressed marker
        if data[0] == 0xFE {
            if data.len() < 5 {
                return Err(PackageError::CompressionError("Invalid uncompressed data".to_string()));
            }
            let size = u32::from_le_bytes(data[1..5].try_into().unwrap()) as usize;
            if data.len() < 5 + size {
                return Err(PackageError::CompressionError(
                    "Truncated uncompressed data".to_string(),
                ));
            }
            return Ok(data[5..5 + size].to_vec());
        }

        let mut result = Vec::with_capacity(expected_size);
        let mut i = 0;

        while i < data.len() && result.len() < expected_size {
            let marker = data[i];
            i += 1;

            if marker == 0xFF {
                // RLE: count + byte
                if i + 2 > data.len() {
                    break;
                }
                let count = data[i] as usize;
                let byte = data[i + 1];
                i += 2;

                for _ in 0..count {
                    if result.len() >= expected_size {
                        break;
                    }
                    result.push(byte);
                }
            } else {
                // Literals
                let count = marker as usize;
                if i + count > data.len() {
                    break;
                }

                for j in 0..count {
                    if result.len() >= expected_size {
                        break;
                    }
                    result.push(data[i + j]);
                }
                i += count;
            }
        }

        if result.len() != expected_size {
            return Err(PackageError::CompressionError(format!(
                "Decompression size mismatch: got {}, expected {}",
                result.len(),
                expected_size
            )));
        }

        Ok(result)
    }
}

impl Default for PackageReader {
    fn default() -> Self {
        Self::new()
    }
}

/// Extract a specific resource from a package.
pub fn extract_resource<P: AsRef<Path>>(package_path: P, resource_path: &str) -> Result<Option<Vec<u8>>, PackageError> {
    let reader = PackageReader::new();
    let package = reader.load(package_path)?;

    for res in package.resources {
        if res.path == resource_path {
            return Ok(Some(res.data));
        }
    }

    Ok(None)
}

/// List all resources in a package.
pub fn list_resources<P: AsRef<Path>>(package_path: P) -> Result<Vec<String>, PackageError> {
    let reader = PackageReader::new();
    let package = reader.load(package_path)?;

    Ok(package.resources.into_iter().map(|r| r.path).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::writer::PackageWriter;
    use std::io::Write;
    use std::sync::Arc;

    use crate::loader::memory::{ExecutableMemory, MemoryAllocator, Protection};
    use crate::loader::settlement::{Settlement, SettlementConfig};
    use simple_simd::SimdTier;
    use tempfile::NamedTempFile;

    struct MockAllocator;

    impl MemoryAllocator for MockAllocator {
        fn allocate(&self, size: usize, _alignment: usize) -> std::io::Result<ExecutableMemory> {
            let layout = std::alloc::Layout::from_size_align(size, 4096).unwrap();
            let ptr = unsafe { std::alloc::alloc(layout) };
            if ptr.is_null() {
                Err(std::io::Error::new(
                    std::io::ErrorKind::OutOfMemory,
                    "Allocation failed",
                ))
            } else {
                Ok(ExecutableMemory {
                    ptr,
                    size,
                    dealloc: |ptr, size| unsafe {
                        let layout = std::alloc::Layout::from_size_align(size, 4096).unwrap();
                        std::alloc::dealloc(ptr, layout);
                    },
                })
            }
        }

        fn protect(&self, _mem: &ExecutableMemory, _prot: Protection) -> std::io::Result<()> {
            Ok(())
        }

        fn free(&self, mem: ExecutableMemory) -> std::io::Result<()> {
            drop(mem);
            Ok(())
        }
    }

    fn empty_settlement() -> Settlement {
        let allocator = Arc::new(MockAllocator);
        let config = SettlementConfig {
            code_region_size: 64 * 1024,
            data_region_size: 64 * 1024,
            reloadable: true,
            executable: false,
        };
        Settlement::new(config, allocator).unwrap()
    }

    fn build_package_bytes(manifest: ManifestSection) -> Vec<u8> {
        PackageWriter::new()
            .build_to_vec(&empty_settlement(), &manifest, &[])
            .unwrap()
    }

    #[test]
    fn test_simple_decompress_empty() {
        let reader = PackageReader::new();
        let result = reader.simple_decompress(&[], 0).unwrap();
        assert!(result.is_empty());
    }

    #[test]
    fn test_simple_decompress_uncompressed() {
        let reader = PackageReader::new();

        // Create uncompressed marker data
        let mut data = vec![0xFE];
        data.extend_from_slice(&5u32.to_le_bytes());
        data.extend_from_slice(b"hello");

        let result = reader.simple_decompress(&data, 5).unwrap();
        assert_eq!(result, b"hello");
    }

    #[test]
    fn test_decompress_rle() {
        let reader = PackageReader::new();

        // RLE encoded: 10 zeros
        let data = vec![0xFF, 10, 0x00];
        let result = reader.simple_decompress(&data, 10).unwrap();
        assert_eq!(result, vec![0u8; 10]);
    }

    #[test]
    fn test_decompress_literals() {
        let reader = PackageReader::new();

        // 5 literal bytes
        let data = vec![5, b'h', b'e', b'l', b'l', b'o'];
        let result = reader.simple_decompress(&data, 5).unwrap();
        assert_eq!(result, b"hello");
    }

    #[test]
    fn test_unpack_resources() {
        let reader = PackageReader::new();

        // Pack a simple resource manually
        let mut data = Vec::new();
        data.extend_from_slice(&1u32.to_le_bytes()); // count

        let path = b"test.txt";
        data.extend_from_slice(&(path.len() as u16).to_le_bytes());
        data.extend_from_slice(path);

        let content = b"test content";
        data.extend_from_slice(&(content.len() as u32).to_le_bytes());
        data.extend_from_slice(content);

        data.extend_from_slice(&crc32(content).to_le_bytes());

        let resources = reader.unpack_resources(&data).unwrap();
        assert_eq!(resources.len(), 1);
        assert_eq!(resources[0].path, "test.txt");
        assert_eq!(resources[0].data, content);
    }

    #[test]
    fn test_loaded_package_exposes_variant_metadata() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                simd_tier: SimdTier::X86_64Avx2,
                runtime_variants: Vec::new(),
            }),
            resources: Vec::new(),
        };

        let metadata = package.variant_metadata();
        assert_eq!(metadata.target_triple.as_deref(), Some("x86_64-unknown-linux-gnu"));
        assert_eq!(metadata.simd_tier, SimdTier::X86_64Avx2);
    }

    #[test]
    fn test_loaded_package_validate_variant_reports_mismatch() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                simd_tier: SimdTier::X86_64Avx2,
                runtime_variants: Vec::new(),
            }),
            resources: Vec::new(),
        };

        let err = package
            .validate_variant(Some("aarch64-unknown-linux-gnu"), SimdTier::X86_64Avx2)
            .unwrap_err();
        assert!(matches!(err, PackageError::IncompatibleVariant(_)));
    }

    #[test]
    fn test_loaded_package_validate_variant_accepts_host_fallback_compatibility() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                simd_tier: SimdTier::X86_64Sse2,
                runtime_variants: Vec::new(),
            }),
            resources: Vec::new(),
        };

        assert!(package
            .validate_variant(Some("x86_64-unknown-linux-gnu"), SimdTier::X86_64Avx512)
            .is_ok());
    }

    #[test]
    fn test_loaded_package_validate_variant_allows_unpinned_variant() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: None,
                simd_tier: SimdTier::Scalar,
                runtime_variants: Vec::new(),
            }),
            resources: Vec::new(),
        };

        assert!(package
            .validate_variant(Some("aarch64-unknown-linux-gnu"), SimdTier::X86_64Avx2)
            .is_ok());
    }

    #[test]
    fn test_load_host_compatible_from_bytes_accepts_matching_variant() {
        let reader = PackageReader::new();
        let bytes = build_package_bytes(ManifestSection {
            manifest_toml: "name = \"demo\"".to_string(),
            lock_toml: None,
            target_triple: Some(Target::host().triple_str().to_string()),
            simd_tier: active_simd_tier(),
            runtime_variants: Vec::new(),
        });

        let package = reader.load_host_compatible_from_bytes(&bytes).unwrap();
        assert_eq!(
            package.variant_metadata().target_triple.as_deref(),
            Some(Target::host().triple_str())
        );
    }

    #[test]
    fn test_load_host_compatible_from_bytes_rejects_mismatched_variant() {
        let reader = PackageReader::new();
        let bytes = build_package_bytes(ManifestSection {
            manifest_toml: "name = \"demo\"".to_string(),
            lock_toml: None,
            target_triple: Some("definitely-not-the-host-triple".to_string()),
            simd_tier: SimdTier::Scalar,
            runtime_variants: Vec::new(),
        });

        let err = reader.load_host_compatible_from_bytes(&bytes).unwrap_err();
        assert!(matches!(err, PackageError::IncompatibleVariant(_)));
    }

    #[test]
    fn test_load_host_compatible_reads_matching_variant_from_file() {
        let reader = PackageReader::new();
        let bytes = build_package_bytes(ManifestSection {
            manifest_toml: "name = \"demo\"".to_string(),
            lock_toml: None,
            target_triple: Some(Target::host().triple_str().to_string()),
            simd_tier: SimdTier::Scalar,
            runtime_variants: Vec::new(),
        });
        let mut file = NamedTempFile::new().unwrap();
        file.write_all(&bytes).unwrap();

        let package = reader.load_host_compatible(file.path()).unwrap();
        assert_eq!(package.variant_metadata().simd_tier, SimdTier::Scalar);
    }

    #[test]
    fn test_selects_best_embedded_runtime_variant() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                simd_tier: SimdTier::Scalar,
                runtime_variants: vec![
                    RuntimeVariantResource {
                        target_triple: "x86_64-unknown-linux-gnu".to_string(),
                        simd_tier: SimdTier::X86_64Sse2,
                        resource_path: "runtime/libsimple_runtime.x86_64_sse2.so".to_string(),
                    },
                    RuntimeVariantResource {
                        target_triple: "x86_64-unknown-linux-gnu".to_string(),
                        simd_tier: SimdTier::X86_64Avx2,
                        resource_path: "runtime/libsimple_runtime.x86_64_avx2.so".to_string(),
                    },
                ],
            }),
            resources: vec![
                ResourceEntry {
                    path: "runtime/libsimple_runtime.x86_64_sse2.so".to_string(),
                    data: vec![1],
                    uncompressed_size: 1,
                    checksum: 1,
                },
                ResourceEntry {
                    path: "runtime/libsimple_runtime.x86_64_avx2.so".to_string(),
                    data: vec![2],
                    uncompressed_size: 1,
                    checksum: 2,
                },
            ],
        };

        let selected = package
            .select_embedded_runtime_resource("x86_64-unknown-linux-gnu", SimdTier::X86_64Avx512)
            .unwrap();
        assert_eq!(selected.path, "runtime/libsimple_runtime.x86_64_avx2.so");
    }

    #[test]
    fn test_selects_embedded_runtime_fallback_when_best_metadata_resource_is_missing() {
        let package = LoadedPackage {
            trailer: PackageTrailer::new(),
            settlement_data: Vec::new(),
            manifest: Some(ManifestSection {
                manifest_toml: "name = \"demo\"".to_string(),
                lock_toml: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                simd_tier: SimdTier::Scalar,
                runtime_variants: vec![
                    RuntimeVariantResource {
                        target_triple: "x86_64-unknown-linux-gnu".to_string(),
                        simd_tier: SimdTier::X86_64Avx2,
                        resource_path: "runtime/libsimple_runtime.x86_64_avx2.so".to_string(),
                    },
                    RuntimeVariantResource {
                        target_triple: "x86_64-unknown-linux-gnu".to_string(),
                        simd_tier: SimdTier::X86_64Sse2,
                        resource_path: "runtime/libsimple_runtime.x86_64_sse2.so".to_string(),
                    },
                ],
            }),
            resources: vec![ResourceEntry {
                path: "runtime/libsimple_runtime.x86_64_sse2.so".to_string(),
                data: vec![1],
                uncompressed_size: 1,
                checksum: 1,
            }],
        };

        let selected = package
            .select_embedded_runtime_resource("x86_64-unknown-linux-gnu", SimdTier::X86_64Avx2)
            .unwrap();
        assert_eq!(selected.path, "runtime/libsimple_runtime.x86_64_sse2.so");
    }

    #[test]
    fn test_load_from_bytes_rejects_invalid_manifest_section() {
        let reader = PackageReader::new();
        let mut bytes = build_package_bytes(ManifestSection {
            manifest_toml: "name = \"demo\"".to_string(),
            lock_toml: None,
            target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
            simd_tier: SimdTier::Scalar,
            runtime_variants: Vec::new(),
        });
        let trailer = PackageTrailer::from_bytes(&bytes).unwrap();
        bytes[trailer.manifest_offset as usize..trailer.manifest_offset as usize + 4]
            .copy_from_slice(&u32::MAX.to_le_bytes());

        let err = reader.load_from_bytes(&bytes).unwrap_err();
        assert!(matches!(err, PackageError::CompressionError(_)));
    }

    #[test]
    fn test_rle_254_non_repeating_prefix_roundtrip() {
        let writer = PackageWriter::new();
        let reader = PackageReader::new();
        let mut payload: Vec<u8> = (0u8..254u8).collect();
        payload.extend(std::iter::repeat(0x41u8).take(128));
        let manifest = ManifestSection {
            manifest_toml: "name = \"rle254\"".to_string(),
            ..Default::default()
        };
        let settlement = empty_settlement();
        let resources = vec![ResourceEntry {
            path: "data/rle254.bin".to_string(),
            data: payload.clone(),
            uncompressed_size: payload.len() as u32,
            checksum: crc32(&payload),
        }];
        let spk_bytes = writer.build_to_vec(&settlement, &manifest, &resources).unwrap();
        let loaded = reader.load_from_bytes(&spk_bytes).unwrap();
        assert_eq!(loaded.resources.len(), 1);
        assert_eq!(loaded.resources[0].data, payload);
    }

    #[test]
    fn test_bidirectional_golden_if_dir_set() {
        let writer = PackageWriter::new();
        let reader = PackageReader::new();
        let mut payload: Vec<u8> = (0u8..254u8).collect();
        payload.extend(std::iter::repeat(0x41u8).take(128));
        let manifest = ManifestSection {
            manifest_toml: "name = \"rust_golden\"".to_string(),
            ..Default::default()
        };
        let settlement = empty_settlement();
        let resources = vec![ResourceEntry {
            path: "data/rust_golden.bin".to_string(),
            data: payload.clone(),
            uncompressed_size: payload.len() as u32,
            checksum: crc32(&payload),
        }];
        let spk_bytes = writer.build_to_vec(&settlement, &manifest, &resources).unwrap();
        let loaded = reader.load_from_bytes(&spk_bytes).unwrap();
        assert_eq!(loaded.resources.len(), 1);
        assert_eq!(loaded.resources[0].path, "data/rust_golden.bin");
        assert_eq!(loaded.resources[0].data, payload);

        if let Ok(dir) = std::env::var("SPK_GOLDEN_DIR") {
            let dir_path = std::path::Path::new(&dir);
            std::fs::create_dir_all(dir_path).unwrap();
            let rust_path = dir_path.join("from_rust.spk");
            std::fs::write(&rust_path, &spk_bytes).unwrap();

            let simple_path = dir_path.join("from_simple.spk");
            if simple_path.exists() {
                let simple_bytes = std::fs::read(&simple_path).unwrap();
                let loaded_simple = reader.load_from_bytes(&simple_bytes).unwrap();
                let rle_res = loaded_simple
                    .resources
                    .iter()
                    .find(|r| r.path == "data/rle254.bin")
                    .expect("from_simple.spk must contain data/rle254.bin");
                assert_eq!(rle_res.data, payload);
                let rt_res = loaded_simple
                    .resources
                    .iter()
                    .find(|r| r.path == "rt/neon.so")
                    .expect("from_simple.spk must contain rt/neon.so");
                assert!(!rt_res.data.is_empty());
            }
        }
    }
}
