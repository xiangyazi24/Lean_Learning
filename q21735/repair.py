from __future__ import annotations

from pathlib import Path
from urllib.request import urlopen

BASE_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ec5d6e09/comms/outbox/refs/MCYCLE-Child19-checked.lean"
    "?token=ACAMU3FT4ZBIAZS4THWY4QDLCNMQJAA"
)
DRAFT_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ce50fd1e/comms/outbox/refs/t20/T20-append-draft.lean"
    "?token=ACAMU3AUPEPQK7L5WTU3HR3LCNMRDAA"
)
PATCH_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/ask-gpt-git/"
    "scratch/q21735/patch.py"
    "?token=ACAMU3HCPP2GULYGD5XQZ73LCNMPJAA"
)


def fetch(url: str) -> str:
    with urlopen(url, timeout=120) as response:
        return response.read().decode("utf-8")


base = fetch(BASE_URL)
draft = fetch(DRAFT_URL)
patch_scope: dict[str, object] = {}
exec(compile(fetch(PATCH_URL), "q21735-private-patch", "exec"), patch_scope)
draft = patch_scope["apply"](draft)  # type: ignore[operator]

root = Path(__file__).resolve().parent
(root / "T20-append-fixed.lean").write_text(draft, encoding="utf-8")
(root / "Main.lean").write_text(base.rstrip() + "\n\n" + draft, encoding="utf-8")
print(f"base lines: {len(base.splitlines())}")
print(f"draft lines: {len(draft.splitlines())}")
print(f"combined lines: {len((base.rstrip() + chr(10) + chr(10) + draft).splitlines())}")
