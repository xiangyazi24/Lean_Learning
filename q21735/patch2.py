from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    draft = replace_decl(
        draft,
        "lemma t20_height_lt_rat (n a b : ℕ)",
        "lemma t20_four_billion_pow20",
        r'''lemma t20_height_lt_rat_real (n a b : ℕ) (hb : 0 < b)
    (h : ((n : ℝ) + 1) ^ b < (2 : ℝ) ^ a) :
    logHeight n < (a : ℝ) / (b : ℝ) := by
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.strictMonoOn_log
    (Set.mem_Ioi.mpr (pow_pos hnp b))
    (Set.mem_Ioi.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) a)) h
  rw [Real.log_pow, Real.log_pow] at hlog
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ht : (b : ℝ) * logHeight n < a := by
    unfold logHeight
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ run19_log_two_pos).2
    exact hlog
  apply (lt_div_iff₀ hbR).2
  simpa only [mul_comm] using ht

lemma t20_height_lt_rat (n a b : ℕ) (hb : 0 < b)
    (h : (n + 1) ^ b < (2 : ℕ) ^ a) :
    logHeight n < (a : ℝ) / (b : ℝ) := by
  have hR : ((n : ℝ) + 1) ^ b < (2 : ℝ) ^ a := by
    exact_mod_cast h
  exact t20_height_lt_rat_real n a b hb hR''',
    )

    marker = "lemma t20_second_length (s q : Run19Row)"
    helper = r'''lemma t20_scaled_pow20_lt (N a b k E d : ℕ) (ha : 0 < a)
    (hscale : a * N ≤ b * 2 ^ k) (hdeg : E + d = 20 * k)
    (hratio : (2 : ℝ) ^ d * ((b : ℝ) / (a : ℝ)) ^ 20 < 1) :
    (N : ℝ) ^ 20 < (2 : ℝ) ^ E := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hscaleR : (a : ℝ) * N ≤ (b : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast hscale
  have hN : (N : ℝ) ≤ ((b : ℝ) / (a : ℝ)) * (2 : ℝ) ^ k := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ haR).2
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hscaleR
  have hp : (N : ℝ) ^ 20 ≤
      (((b : ℝ) / (a : ℝ)) * (2 : ℝ) ^ k) ^ 20 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) hN 20
  calc
    (N : ℝ) ^ 20 ≤ (((b : ℝ) / (a : ℝ)) * (2 : ℝ) ^ k) ^ 20 := hp
    _ = ((b : ℝ) / (a : ℝ)) ^ 20 * (2 : ℝ) ^ (k * 20) := by
      rw [mul_pow, ← pow_mul]
    _ = (2 : ℝ) ^ E *
        ((2 : ℝ) ^ d * ((b : ℝ) / (a : ℝ)) ^ 20) := by
      rw [show k * 20 = E + d by omega, pow_add]
      ring
    _ < (2 : ℝ) ^ E * 1 :=
      mul_lt_mul_of_pos_left hratio (pow_pos (by norm_num) _)
    _ = (2 : ℝ) ^ E := by ring

'''
    if draft.count(marker) != 1:
        raise RuntimeError("t20_second_length marker did not match")
    draft = draft.replace(marker, helper + marker)

    draft = replace_decl(
        draft,
        marker,
        "lemma t20_residue_mod",
        r'''lemma t20_second_length (s q : Run19Row) (hs : Run19Good s)
    (hq : Run19Good q) (hyz : s.z = q.n)
    (hZ : (639 : ℝ) / 20 < logHeight q.n)
    (N R j : ℕ) (hN : (s.n : ℝ) + 1 < (N : ℝ))
    (hpow : (N : ℝ) ^ 20 < (2 : ℝ) ^ R)
    (hmargin : (R : ℝ) / 20 + (179 / 306 : ℝ) * ((j : ℝ) - 1) - 1 +
      1 / 1000 < 639 / 20) :
    j ≤ s.k := by
  have hp : ((s.n : ℝ) + 1) ^ 20 < (2 : ℝ) ^ R :=
    (pow_lt_pow_left₀ hN (by positivity) (by decide : (20 : ℕ) ≠ 0)).trans hpow
  have hu := t20_height_lt_rat_real s.n R 20 (by decide) hp
  have hg := t20_growth s q hs hq hyz
  have he : (1 : ℝ) ≤ s.e := by exact_mod_cast hs.2.2.2.1
  by_contra! hh
  have hn' : s.k + 1 ≤ j := by omega
  have hR : (s.k : ℝ) + 1 ≤ j := by exact_mod_cast hn'
  linarith only [hmargin, hu, hg, hZ, he, hR]''',
    )

    replacements = {
        r'''  have hl := t20_second_length s q hs hq hyz hZ 1522157007 611 5 (hu.trans hU)
    (by exact Nat.le_of_ble_eq_true rfl) (by norm_num)''':
        r'''  have hpow : (1522157007 : ℝ) ^ 20 < (2 : ℝ) ^ 611 :=
    t20_scaled_pow20_lt 1522157007 141 100 31 611 9 (by norm_num)
      (Nat.le_of_ble_eq_true rfl) (by omega) (by norm_num)
  have hl := t20_second_length s q hs hq hyz hZ 1522157007 611 5
    (hu.trans hU) hpow (by norm_num)''',
        r'''  have hl := t20_second_length s q hs hq hyz hZ 2279344904 622 4 (hu.trans hU)
    (by exact Nat.le_of_ble_eq_true rfl) (by norm_num)''':
        r'''  have hpow : (2279344904 : ℝ) ^ 20 < (2 : ℝ) ^ 622 :=
    t20_scaled_pow20_lt 2279344904 99 53 32 622 18 (by norm_num)
      (Nat.le_of_ble_eq_true rfl) (by omega) (by norm_num)
  have hl := t20_second_length s q hs hq hyz hZ 2279344904 622 4
    (hu.trans hU) hpow (by norm_num)''',
        r'''  have hl := t20_second_length s q hs hq hyz hZ 1147453665 602 5 (hu.trans hU)
    (by exact Nat.le_of_ble_eq_true rfl) (by norm_num)''':
        r'''  have hpow : (1147453665 : ℝ) ^ 20 < (2 : ℝ) ^ 602 :=
    t20_scaled_pow20_lt 1147453665 99 53 31 602 18 (by norm_num)
      (Nat.le_of_ble_eq_true rfl) (by omega) (by norm_num)
  have hl := t20_second_length s q hs hq hyz hZ 1147453665 602 5
    (hu.trans hU) hpow (by norm_num)''',
        r'''  have hl := t20_second_length s q hs hq hyz hZ 1715344588 614 4 (hu.trans hU)
    (by exact Nat.le_of_ble_eq_true rfl) (by norm_num)''':
        r'''  have hpow : (1715344588 : ℝ) ^ 20 < (2 : ℝ) ^ 614 :=
    t20_scaled_pow20_lt 1715344588 5 4 31 614 6 (by norm_num)
      (Nat.le_of_ble_eq_true rfl) (by omega) (by norm_num)
  have hl := t20_second_length s q hs hq hyz hZ 1715344588 614 4
    (hu.trans hU) hpow (by norm_num)''',
    }
    for old, new in replacements.items():
        count = draft.count(old)
        if count != 1:
            raise RuntimeError(f"large-power call matched {count} times")
        draft = draft.replace(old, new)

    return draft
