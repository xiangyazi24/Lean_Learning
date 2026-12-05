from __future__ import annotations

from pathlib import Path
from urllib.request import urlopen

from patch1 import apply as apply1
from patch2 import apply as apply2
from patch3 import apply as apply3
from patch4 import apply as apply4

BASE_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ec5d6e09/comms/outbox/refs/MCYCLE-Child19-checked.lean"
    "?token=ACAMU3CTJGV5P4OCVHV6OCTLCNOCFAA"
)
DRAFT_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ce50fd1e/comms/outbox/refs/t20/T20-append-draft.lean"
    "?token=ACAMU3BHZD2QDZRZVXYAGLLLCNOCXAA"
)


def fetch(url: str) -> str:
    with urlopen(url, timeout=120) as response:
        return response.read().decode("utf-8")


base = fetch(BASE_URL)
draft = fetch(DRAFT_URL)
for apply_patch in (apply1, apply2, apply3, apply4):
    draft = apply_patch(draft)

root = Path(__file__).resolve().parent
(root / "T20-append-fixed.lean").write_text(draft, encoding="utf-8")
(root / "Main.lean").write_text(base.rstrip() + "\n\n" + draft, encoding="utf-8")
print(f"base lines: {len(base.splitlines())}")
print(f"draft lines: {len(draft.splitlines())}")
print(f"combined lines: {len((base.rstrip() + chr(10) + chr(10) + draft).splitlines())}")
