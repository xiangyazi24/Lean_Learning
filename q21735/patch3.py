from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    old = r'''  have hPP : p^75 < ((2:ℕ)^(j+1))^75 := Nat.pow_lt_pow_left hhi (by decide)
  have hfac : (2:ℕ)^107 =128*2^100 := rfl
  have hnat : 32*(2:ℕ)^100*p^75 < 2^(p/17200) := by
    have hpos : 0 < 32*(2:ℕ)^100 := by decide'''
    new = r'''  have hPP : p ^ 75 < ((2 : ℕ) ^ (j + 1)) ^ 75 :=
    Nat.pow_lt_pow_left hhi (by decide)
  have hseven : (2 : ℕ) ^ 7 = 128 := rfl
  have hfac : (2 : ℕ) ^ 107 = 128 * 2 ^ 100 := by
    rw [show 107 = 7 + 100 by omega, pow_add, hseven]
  have hpow100 : 0 < (2 : ℕ) ^ 100 := pow_pos (by decide) _
  have hnat : 32 * (2 : ℕ) ^ 100 * p ^ 75 < 2 ^ (p / 17200) := by
    have hpos : 0 < 32 * (2 : ℕ) ^ 100 :=
      Nat.mul_pos (by decide) hpow100'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_tail large-power block did not match")
    draft = draft.replace(old, new)

    draft = replace_decl(
        draft,
        "lemma t20_last_low_address (l e a z m c : ℕ)",
        "end CycleMinima\n\nnamespace CycleMinima\nopen scoped BigOperators",
        r'''lemma t20_last_low_address_6_11 (l e a z m c : ℕ)
    (hl : 6 ≤ l) (hl' : l ≤ 11) (he : 1 ≤ e) (ha : 0 < a)
    (hm : 35 ≤ l + m) (hE : 306000 * e + 596394 ≤ 179000 * l)
    (hY : (2 : ℕ) ^ l * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ l * a)
    (hZ : z + 1 = 2 ^ m * c) :
    l = 19 ∧ e = 5 ∧ a = 1523 := by
  interval_cases l
  · exact t20_last_low_length_6 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_7 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_8 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_9 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_10 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_11 e a z m c he ha hm hE hY hEq hZ

lemma t20_last_low_address_12_17 (l e a z m c : ℕ)
    (hl : 12 ≤ l) (hl' : l ≤ 17) (he : 1 ≤ e) (ha : 0 < a)
    (hm : 35 ≤ l + m) (hE : 306000 * e + 596394 ≤ 179000 * l)
    (hY : (2 : ℕ) ^ l * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ l * a)
    (hZ : z + 1 = 2 ^ m * c) :
    l = 19 ∧ e = 5 ∧ a = 1523 := by
  interval_cases l
  · exact t20_last_low_length_12 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_13 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_14 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_15 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_16 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_17 e a z m c he ha hm hE hY hEq hZ

lemma t20_last_low_address_18_23 (l e a z m c : ℕ)
    (hl : 18 ≤ l) (hl' : l ≤ 23) (he : 1 ≤ e) (ha : 0 < a)
    (hm : 35 ≤ l + m) (hE : 306000 * e + 596394 ≤ 179000 * l)
    (hY : (2 : ℕ) ^ l * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ l * a)
    (hZ : z + 1 = 2 ^ m * c) :
    l = 19 ∧ e = 5 ∧ a = 1523 := by
  interval_cases l
  · exact t20_last_low_length_18 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_19 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_20 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_21 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_22 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_23 e a z m c he ha hm hE hY hEq hZ

lemma t20_last_low_address_24_29 (l e a z m c : ℕ)
    (hl : 24 ≤ l) (hl' : l ≤ 29) (he : 1 ≤ e) (ha : 0 < a)
    (hm : 35 ≤ l + m) (hE : 306000 * e + 596394 ≤ 179000 * l)
    (hY : (2 : ℕ) ^ l * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ l * a)
    (hZ : z + 1 = 2 ^ m * c) :
    l = 19 ∧ e = 5 ∧ a = 1523 := by
  interval_cases l
  · exact t20_last_low_length_24 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_25 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_26 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_27 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_28 e a z m c he ha hm hE hY hEq hZ
  · exact t20_last_low_length_29 e a z m c he ha hm hE hY hEq hZ

lemma t20_last_low_address (l e a z m c : ℕ)
    (hl : 6 ≤ l) (hl' : l ≤ 29) (he : 1 ≤ e) (ha : 0 < a)
    (hm : 35 ≤ l + m) (hE : 306000 * e + 596394 ≤ 179000 * l)
    (hY : (2 : ℕ) ^ l * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ l * a)
    (hZ : z + 1 = 2 ^ m * c) :
    l = 19 ∧ e = 5 ∧ a = 1523 := by
  by_cases h11 : l ≤ 11
  · exact t20_last_low_address_6_11 l e a z m c hl h11 he ha hm hE hY hEq hZ
  by_cases h17 : l ≤ 17
  · exact t20_last_low_address_12_17 l e a z m c (by omega) h17 he ha hm hE hY hEq hZ
  by_cases h23 : l ≤ 23
  · exact t20_last_low_address_18_23 l e a z m c (by omega) h23 he ha hm hE hY hEq hZ
  exact t20_last_low_address_24_29 l e a z m c (by omega) hl' he ha hm hE hY hEq hZ

end CycleMinima

namespace CycleMinima
open scoped BigOperators''',
    )

    return draft
