# Source this file from the benchmark download and status scripts.
config="$(dirname "${BASH_SOURCE[0]}")/../.mac-tools/benchmark-host"
if [[ -z ${RATTLE_SSH_HOST:-} && -f "$config" ]]; then
  {
    IFS= read -r RATTLE_SSH_HOST
    IFS= read -r saved_dir
  } < "$config"
  RATTLE_REMOTE_DIR=${RATTLE_REMOTE_DIR:-$saved_dir}
fi
: "${RATTLE_SSH_HOST:?Set RATTLE_SSH_HOST to your SSH alias or user@host}"
RATTLE_REMOTE_DIR=${RATTLE_REMOTE_DIR:-rattle-3237c149}
if [[ "$RATTLE_SSH_HOST" == -* || ! "$RATTLE_REMOTE_DIR" =~ ^[a-zA-Z0-9_./-]+$ ]]; then
  echo "Invalid SSH host or remote directory" >&2
  exit 1
fi
