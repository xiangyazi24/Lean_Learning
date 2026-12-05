from __future__ import annotations


def apply(draft: str) -> str:
    replacements = {
        "t20_row_congr 11 4 a z m c 28 hEq hZ (by omega)":
            "t20_row_congr 11 4 a z m c 28 hEq hZ "
            "(t20_clock_modulus_bound_exact 11 4 m 28 hm (Nat.le_of_ble_eq_true rfl))",
        "t20_row_congr 19 5 a z m c 21 hEq hZ (by omega)":
            "t20_row_congr 19 5 a z m c 21 hEq hZ "
            "(t20_clock_modulus_bound_exact 19 5 m 21 hm (Nat.le_of_ble_eq_true rfl))",
        "t20_row_congr 19 6 a z m c 22 hEq hZ (by omega)":
            "t20_row_congr 19 6 a z m c 22 hEq hZ "
            "(t20_clock_modulus_bound_exact 19 6 m 22 hm (Nat.le_of_ble_eq_true rfl))",
        "t20_row_congr 22 10 a z m c 23 hEq hZ (by omega)":
            "t20_row_congr 22 10 a z m c 23 hEq hZ "
            "(t20_clock_modulus_bound_exact 22 10 m 23 hm (Nat.le_of_ble_eq_true rfl))",
    }
    for old, new in replacements.items():
        count = draft.count(old)
        if count != 1:
            raise RuntimeError(f"secondary clock bound matched {count} times: {old}")
        draft = draft.replace(old, new)
    return draft
