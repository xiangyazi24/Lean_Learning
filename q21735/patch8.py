from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    draft = replace_decl(
        draft,
        "lemma t20_four_billion_pow20 :",
        "lemma t20_growth",
        r'''lemma t20_nat_pow20_scale (N b k d E : ℕ)
    (hscale : N ≤ b * 2 ^ k) (hsmall : b ^ 20 < 2 ^ d)
    (hE : d + k * 20 = E) :
    N ^ 20 < 2 ^ E := by
  calc
    N ^ 20 ≤ (b * 2 ^ k) ^ 20 := Nat.pow_le_pow_left hscale 20
    _ = b ^ 20 * 2 ^ (k * 20) := by rw [mul_pow, ← pow_mul]
    _ < 2 ^ d * 2 ^ (k * 20) :=
      Nat.mul_lt_mul_of_pos_right hsmall (pow_pos (by decide) _)
    _ = 2 ^ E := by rw [← pow_add, hE]

lemma t20_four_billion_pow20 :
    (4000000000 : ℕ) ^ 20 < 2 ^ 639 := by
  apply t20_nat_pow20_scale 4000000000 239 24 159 639
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · rfl

lemma t20_low_height (n : ℕ) (h : n + 1 < 4000000000) :
    logHeight n < 639 / 20 := by
  have hh : (n + 1) ^ 20 < (2 : ℕ) ^ 639 :=
    (Nat.pow_le_pow_left h.le 20).trans_lt t20_four_billion_pow20
  exact t20_height_lt_rat n 639 20 (by decide) hh

lemma t20_rank_nat (n : ℕ) (h : (639 : ℝ) / 20 < logHeight n) :
    4000000000 ≤ n := by
  by_contra! hn
  have hn' : n + 1 ≤ 4000000000 := by omega
  have hh : (n + 1) ^ 20 < (2 : ℕ) ^ 639 :=
    (Nat.pow_le_pow_left hn' 20).trans_lt t20_four_billion_pow20
  have hu := t20_height_lt_rat n 639 20 (by decide) hh
  linarith only [h, hu]''',
    )
    return draft
