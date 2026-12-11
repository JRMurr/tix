//! RSS limit for LSP inference.
//!
//! Every inference the server runs (edited files, demand-inferred imports,
//! warmup) checks process RSS against this limit and bails out with partial
//! results and an `InferenceAborted` diagnostic when it is exceeded.
//!
//! The limit is process-wide, not per inference: inferences run concurrently,
//! so one large inference can push RSS over the limit and make an unrelated
//! small inference bail too.

const MIB_PER_GIB: u64 = 1024;

/// Upper bound on the default limit.
const DEFAULT_CAP_MIB: u64 = 2 * MIB_PER_GIB;

/// Default limit as a fraction of physical RAM: 1/4.
const DEFAULT_RAM_DIVISOR: u64 = 4;

/// Env var overriding the default limit, in MiB. `0` disables the limit.
pub const MEM_LIMIT_ENV: &str = "TIX_MEM_LIMIT";

/// Limit value that disables the limit.
const DISABLED: u64 = 0;

/// Default limit: min(2 GiB, 25% of physical RAM). `total_mib == 0` means
/// detection failed; fall back to the cap.
fn default_limit_mib(total_mib: u64) -> u64 {
    if total_mib == 0 {
        return DEFAULT_CAP_MIB;
    }

    DEFAULT_CAP_MIB.min(total_mib / DEFAULT_RAM_DIVISOR)
}

/// Resolve the RSS limit in MiB. Precedence: CLI flag, then env var, then
/// default. `0` from either source disables the limit (`None`). An
/// unparsable env value falls back to the default.
fn resolve_limit_mib(total_mib: u64, cli: Option<u64>, env: Option<&str>) -> Option<u64> {
    let default = default_limit_mib(total_mib);

    let mib = match (cli, env) {
        (Some(mib), _) => mib,
        (None, Some(val)) => val.trim().parse::<u64>().unwrap_or_else(|_| {
            log::warn!("Invalid {MEM_LIMIT_ENV} value '{val}', using default {default} MiB");
            default
        }),
        (None, None) => default,
    };

    (mib != DISABLED).then_some(mib)
}

/// Detect total physical memory via sysconf. Returns MiB, or 0 on failure.
#[cfg(unix)]
fn total_memory_mib() -> u64 {
    const BYTES_PER_MIB: u64 = 1024 * 1024;

    // SAFETY: sysconf is a standard POSIX function with no unsafe preconditions.
    let pages = unsafe { libc::sysconf(libc::_SC_PHYS_PAGES) };
    let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if pages <= 0 || page_size <= 0 {
        return 0;
    }

    (pages as u64 * page_size as u64) / BYTES_PER_MIB
}

#[cfg(not(unix))]
fn total_memory_mib() -> u64 {
    0
}

/// RSS limit in MB for inference, or `None` if disabled. `cli` is the
/// `tix lsp --mem-limit` value, which takes priority over `TIX_MEM_LIMIT`.
pub fn rss_limit_mb(cli: Option<u64>) -> Option<f64> {
    let total_mib = total_memory_mib();
    if total_mib > 0 {
        log::info!("Detected system memory: {total_mib} MiB");
    }

    let env = std::env::var(MEM_LIMIT_ENV).ok();
    let Some(mib) = resolve_limit_mib(total_mib, cli, env.as_deref()) else {
        log::info!("Inference memory limit disabled");
        return None;
    };

    log::info!("RSS limit for inference: {mib} MiB");
    Some(mib as f64)
}

#[cfg(test)]
mod tests {
    use super::*;

    const GIB: u64 = MIB_PER_GIB;

    #[test]
    fn default_is_quarter_of_small_ram() {
        assert_eq!(resolve_limit_mib(4 * GIB, None, None), Some(GIB));
    }

    #[test]
    fn default_capped_at_2gib() {
        assert_eq!(resolve_limit_mib(64 * GIB, None, None), Some(2 * GIB));
        assert_eq!(resolve_limit_mib(8 * GIB, None, None), Some(2 * GIB));
    }

    #[test]
    fn default_when_ram_unknown() {
        assert_eq!(resolve_limit_mib(0, None, None), Some(2 * GIB));
    }

    #[test]
    fn env_overrides_default() {
        assert_eq!(resolve_limit_mib(64 * GIB, None, Some("8192")), Some(8192));
    }

    #[test]
    fn env_zero_disables() {
        assert_eq!(resolve_limit_mib(64 * GIB, None, Some("0")), None);
    }

    #[test]
    fn invalid_env_uses_default() {
        assert_eq!(resolve_limit_mib(4 * GIB, None, Some("lots")), Some(GIB));
    }

    #[test]
    fn cli_beats_env() {
        assert_eq!(resolve_limit_mib(4 * GIB, Some(512), Some("0")), Some(512));
        assert_eq!(resolve_limit_mib(4 * GIB, Some(0), Some("512")), None);
    }
}
