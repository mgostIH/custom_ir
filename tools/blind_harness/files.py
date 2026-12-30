"""Filesystem boundary shared by packaging, isolated evaluation and trusted replay."""

from __future__ import annotations

import os
from pathlib import Path
import stat

from .schema import SchemaError


def kernel_overflow_uid() -> int | None:
    try:
        return int(Path("/proc/sys/kernel/overflowuid").read_text(encoding="utf-8").strip())
    except (OSError, ValueError):
        return None


def ancestors_safe(candidate: Path, uid: int, overflow_uid: int | None) -> bool:
    """Reject symlinks, unmapped owners and non-sticky writable ancestors."""
    if overflow_uid is None or overflow_uid in (0, uid):
        return False
    candidate = candidate.absolute()
    if ".." in candidate.parts:
        return False
    for node in (candidate, *candidate.parents):
        try:
            st = node.lstat()
        except OSError:
            return False
        if not stat.S_ISDIR(st.st_mode) or st.st_uid not in (0, uid):
            return False
        if st.st_mode & 0o022 and not st.st_mode & stat.S_ISVTX:
            return False
    return True


def private_directory(path: Path) -> None:
    """Do not adopt a public directory or chmod a path supplied by another owner."""
    if not path.exists():
        if not path.parent.exists():
            private_directory(path.parent)
        if not ancestors_safe(path.parent, os.geteuid(), kernel_overflow_uid()):
            raise SchemaError(f"untrusted directory parent: {path.parent}")
        path.mkdir(mode=0o700)
    st = path.lstat()
    if (st.st_uid != os.geteuid() or stat.S_IMODE(st.st_mode) != 0o700
            or not ancestors_safe(path, os.geteuid(), kernel_overflow_uid())):
        raise SchemaError(f"expected private directory: {path}")


def read_regular(path: Path, max_bytes: int | None = None) -> bytes:
    """Check the opened object, not just the pathname inspected before open."""
    if max_bytes is not None and max_bytes < 0:
        raise ValueError("max_bytes must be non-negative")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise OSError("not a regular file")
        if max_bytes is None:
            return stream.read()
        raw = stream.read(max_bytes + 1)
        if len(raw) > max_bytes:
            raise ValueError(f"file exceeds {max_bytes} byte limit: {path}")
        return raw
