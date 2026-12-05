from __future__ import annotations

import re


def apply(draft: str) -> str:
    pattern = re.compile(r"(have hi : Nat\.ModEq[^\n]* :=) by decide")
    draft, count = pattern.subn(r"\1 by\n    norm_num [Nat.ModEq]", draft)
    if count < 20:
        raise RuntimeError(f"expected at least 20 closed inverse certificates, found {count}")

    old = "(by decide) (by omega) (by decide) hc (by decide)"
    new = "(by norm_num) (by omega) (by norm_num) hc (by norm_num [Nat.ModEq])"
    count = draft.count(old)
    if count == 0:
        raise RuntimeError("no closed residue certificate bundle found")
    draft = draft.replace(old, new)
    return draft
