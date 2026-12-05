from __future__ import annotations

from pathlib import Path
from urllib.request import urlopen

BASE_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ec5d6e09/comms/outbox/refs/MCYCLE-Child19-checked.lean"
    "?token=ACAMU3GJIFNBZMQEVKF7RMLLCNNPNAA"
)
DRAFT_URL = (
    "https://raw.githubusercontent.com/xiangyazi24/collatz-frontier/"
    "ce50fd1e/comms/outbox/refs/t20/T20-append-draft.lean"
    "?token=ACAMU3CAQSHK5ZXKFJI7FVTLCNNP7AA"
)
PATCH_URLS = [
    "https://raw.githubusercontent.com/xiangyazi24/ask-gpt-git/scratch/q21735/patch.py?token=ACAMU3D364JBECVPPD7XACLLCNNM7AA",
    "https://raw.githubusercontent.com/xiangyazi24/ask-gpt-git/scratch/q21735/patch2.py?token=ACAMU3EVY5ZQZFEQ7RHHNJLLCNNM7AA",
    "https://raw.githubusercontent.com/xiangyazi24/ask-gpt-git/scratch/q21735/patch3.py?token=ACAMU3GB3AKX7UVDL7WJEC3LCNNM7AA",
    "https://raw.githubusercontent.com/xiangyazi24/ask-gpt-git/scratch/q21735/patch4.py?token=ACAMU3DT7DLQXULOO5LGVXDLCNNM7AA",
]


def fetch(url: str) -> str:
    with urlopen(url, timeout=120) as response:
        return response.read().decode("utf-8")


base = fetch(BASE_URL)
draft = fetch(DRAFT_URL)
for index, patch_url in enumerate(PATCH_URLS, start=1):
    patch_scope: dict[str, object] = {}
    exec(compile(fetch(patch_url), f"q21735-private-patch-{index}", "exec"), patch_scope)
    draft = patch_scope["apply"](draft)  # type: ignore[operator]

root = Path(__file__).resolve().parent
(root / "T20-append-fixed.lean").write_text(draft, encoding="utf-8")
(root / "Main.lean").write_text(base.rstrip() + "\n\n" + draft, encoding="utf-8")
print(f"base lines: {len(base.splitlines())}")
print(f"draft lines: {len(draft.splitlines())}")
print(f"combined lines: {len((base.rstrip() + chr(10) + chr(10) + draft).splitlines())}")
