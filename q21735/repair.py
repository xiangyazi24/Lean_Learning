from __future__ import annotations

from pathlib import Path
from urllib.request import urlopen

BASE_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ec5d6e09/comms/outbox/refs/MCYCLE-Child19-checked.lean"
    "?token=ACAMU3FIQ6ZM5K5EHOUNXBLLCNLE5AA"
)
DRAFT_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ce50fd1e/comms/outbox/refs/t20/T20-append-draft.lean"
    "?token=ACAMU3AU4QNQ2DMNND4AVGDLCNLJFAA"
)


def fetch(url: str) -> str:
    with urlopen(url, timeout=120) as response:
        return response.read().decode("utf-8")


base = fetch(BASE_URL)
draft = fetch(DRAFT_URL)

replacements: list[tuple[str, str]] = []

for old, new in replacements:
    count = draft.count(old)
    if count != 1:
        raise RuntimeError(f"replacement matched {count} times, expected 1:\n{old[:200]}")
    draft = draft.replace(old, new)

root = Path(__file__).resolve().parent
(root / "T20-append-fixed.lean").write_text(draft, encoding="utf-8")
(root / "Main.lean").write_text(base.rstrip() + "\n\n" + draft, encoding="utf-8")
print(f"base lines: {len(base.splitlines())}")
print(f"draft lines: {len(draft.splitlines())}")
print(f"combined lines: {len((base.rstrip() + chr(10) + chr(10) + draft).splitlines())}")
