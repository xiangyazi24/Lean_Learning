from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    draft = replace_decl(
        draft,
        "lemma child20_tail_base (j : ℕ) :",
        "lemma child20_tail_floor",
        r'''lemma child20_tail_base_zero :
    (107 + 75 * (26 + 0 + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + 0) :=
  Nat.le_of_ble_eq_true rfl

lemma child20_tail_base (j : ℕ) :
    (107 + 75 * (26 + j + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + j) := by
  induction j with
  | zero => exact child20_tail_base_zero
  | succ j ih =>
    have hh : (107 + 75 * (26 + (j + 1) + 1)) * 17200 ≤
        (107 + 75 * (26 + j + 1)) * 17200 * 2 := by
      omega
    calc
      _ ≤ _ := hh
      _ ≤ (2 : ℕ) ^ (26 + j) * 2 := Nat.mul_le_mul_right 2 ih
      _ = (2 : ℕ) ^ ((26 + j) + 1) := by rw [pow_succ]
      _ = (2 : ℕ) ^ (26 + (j + 1)) := by
        rw [show (26 + j) + 1 = 26 + (j + 1) by omega]''',
    )

    draft = replace_decl(
        draft,
        "lemma t20_row_congr (k e a z m c q : ℕ)",
        "lemma t20_inverse_shift",
        r'''lemma t20_row_congr (k e a z m c q : ℕ)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ k * a)
    (hZ : z + 1 = 2 ^ m * c) (hq : q ≤ e + m) :
    Nat.ModEq (2 ^ q) (3 ^ k * a + 2 ^ e) 1 := by
  have hh : 3 ^ k * a + 2 ^ e = (2 : ℕ) ^ (e + m) * c + 1 := by
    rw [← hEq, pow_add, Nat.mul_assoc, ← hZ]
    ring
  obtain ⟨v, hv⟩ := run19_two_pow_factor (e + m) q hq
  rw [hh, hv, Nat.mul_assoc]
  unfold Nat.ModEq
  simp [Nat.add_mod, Nat.mul_mod]''',
    )

    draft = replace_decl(
        draft,
        "lemma t20_low_height (n : ℕ)",
        "lemma t20_growth",
        r'''lemma t20_four_billion_pow20 :
    (4000000000 : ℕ) ^ 20 < 2 ^ 639 := by
  have hscale : (4000000000 : ℕ) ≤ 239 * 2 ^ 24 :=
    Nat.le_of_ble_eq_true rfl
  have hpow := Nat.pow_le_pow_left hscale 20
  have hsmall : (239 : ℕ) ^ 20 < 2 ^ 159 :=
    Nat.le_of_ble_eq_true rfl
  calc
    (4000000000 : ℕ) ^ 20 ≤ (239 * 2 ^ 24) ^ 20 := hpow
    _ = 239 ^ 20 * 2 ^ (24 * 20) := by rw [mul_pow, ← pow_mul]
    _ < 2 ^ 159 * 2 ^ (24 * 20) :=
      Nat.mul_lt_mul_of_pos_right hsmall (pow_pos (by decide) _)
    _ = 2 ^ 639 := by
      rw [← pow_add]
      rw [show 159 + 24 * 20 = 639 by omega]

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

    old = r'''  have hl : 6≤r.k := by
    by_contra! hh
    have hkr : (r.k:ℝ)≤5 := by exact_mod_cast (show r.k≤5 by omega)
    linarith only [g1,hu,hZ,he,hkr]
  have hm : 35≤r.k+s.k := by
    by_contra! hh
    have hnat : r.k+s.k≤34 := by omega
    have hr' : (r.k:ℝ)+(s.k:ℝ)≤34 := by exact_mod_cast hnat
    linarith only [g1,g2,hu,hW,he,he',hr']'''
    new = r'''  have hl : 6 ≤ r.k := by
    by_contra! hh
    have hkrN : r.k ≤ 5 := by omega
    have hkr : (r.k : ℝ) ≤ 5 := by exact_mod_cast hkrN
    have hcoef : (179 / 306 : ℝ) * r.k ≤ (179 / 306 : ℝ) * 5 :=
      mul_le_mul_of_nonneg_left hkr (by norm_num)
    have hconst :
        (30 : ℝ) + (179 / 306 : ℝ) * 5 - 1 + 1 / 1000 < 639 / 20 := by
      norm_num
    have hslt : logHeight s.n < 639 / 20 := by
      linarith only [g1, hu, he, hcoef, hconst]
    linarith only [hZ, hslt]
  have hm : 35 ≤ r.k + s.k := by
    by_contra! hh
    have hnat : r.k + s.k ≤ 34 := by omega
    have hr' : (r.k : ℝ) + (s.k : ℝ) ≤ 34 := by exact_mod_cast hnat
    have hcoef :
        (179 / 306 : ℝ) * ((r.k : ℝ) + (s.k : ℝ)) ≤
          (179 / 306 : ℝ) * 34 :=
      mul_le_mul_of_nonneg_left hr' (by norm_num)
    have hconst :
        (30 : ℝ) + (179 / 306 : ℝ) * 34 - 2 + 2 / 1000 < 483 / 10 := by
      norm_num
    have hqLt : logHeight q.n < 483 / 10 := by
      linarith only [g1, g2, hu, he, he', hcoef, hconst]
    linarith only [hW, hqLt]'''
    if draft.count(old) != 1:
        raise RuntimeError("t20_last_low threshold block did not match exactly")
    draft = draft.replace(old, new)

    draft = replace_decl(
        draft,
        "lemma t20_range_get (i : ℕ)",
        "structure Run20Rank",
        r'''lemma t20_range_get (i : ℕ) (hi : i < 20) {d : ℕ} :
    (List.range 20).getD i d = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]''',
    )

    old = r'''lemma third (S : Run20Rank D) (hp : 190537≤D.p) (j : ℕ) (hj : 2≤j) (hj' : j<20) :
    (639:ℝ)/20<D.u (S.idx j) := by
  have hpR : (190537:ℝ)≤D.p := by exact_mod_cast hp
  have h := S.rank_gt 2 (by decide) (559/20) 6810
    (by norm_num [geomCapacity,growthRatio]) (by norm_num; linarith only [hpR])
  have hm := S.mono 2 j hj hj'
  have hu := (D.v_bounds (S.idx j)).1
  linarith only [h,hm,hu]

lemma fourth (S : Run20Rank D) (hp : 190537≤D.p) (j : ℕ) (hj : 3≤j) (hj' : j<20) :
    (48:ℝ)<D.u (S.idx j) := by
  have hpR : (190537:ℝ)≤D.p := by exact_mod_cast hp
  have h := S.rank_gt 3 (by decide) 44 4296
    (by norm_num [geomCapacity,growthRatio]) (by norm_num; linarith only [hpR])
  have hm := S.mono 3 j hj hj'
  have hu := (D.v_bounds (S.idx j)).1
  linarith only [h,hm,hu]'''
    new = r'''lemma third (S : Run20Rank D) (hp : 190537 ≤ D.p) (j : ℕ)
    (hj : 2 ≤ j) (hj' : j < 20) :
    (639 : ℝ) / 20 < D.u (S.idx j) := by
  have hpR : (190537 : ℝ) ≤ D.p := by exact_mod_cast hp
  have hcap : geomCapacity growthRatio (20 - 2) ≤ (6810 : ℝ) := by
    norm_num [geomCapacity, growthRatio]
  have hclosed :
      (108 : ℝ) + ((2 : ℝ) + 6810) * (559 / 20 : ℝ) < 190537 := by
    norm_num
  have harg :
      (108 : ℝ) + ((2 : ℝ) + 6810) * (559 / 20 : ℝ) < (D.p : ℝ) :=
    hclosed.trans_le hpR
  have h := S.rank_gt 2 (by decide) (559 / 20) 6810 hcap harg
  have hm := S.mono 2 j hj hj'
  have hu := (D.v_bounds (S.idx j)).1
  linarith only [h, hm, hu]

lemma fourth (S : Run20Rank D) (hp : 190537 ≤ D.p) (j : ℕ)
    (hj : 3 ≤ j) (hj' : j < 20) :
    (48 : ℝ) < D.u (S.idx j) := by
  have hpR : (190537 : ℝ) ≤ D.p := by exact_mod_cast hp
  have hcap : geomCapacity growthRatio (20 - 3) ≤ (4296 : ℝ) := by
    norm_num [geomCapacity, growthRatio]
  have hclosed :
      (108 : ℝ) + ((3 : ℝ) + 4296) * 44 < 190537 := by
    norm_num
  have harg :
      (108 : ℝ) + ((3 : ℝ) + 4296) * 44 < (D.p : ℝ) :=
    hclosed.trans_le hpR
  have h := S.rank_gt 3 (by decide) 44 4296 hcap harg
  have hm := S.mono 3 j hj hj'
  have hu := (D.v_bounds (S.idx j)).1
  linarith only [h, hm, hu]'''
    if draft.count(old) != 1:
        raise RuntimeError("Run20Rank third/fourth block did not match exactly")
    draft = draft.replace(old, new)

    old = "exact add_le_add (logCharge_le n hn) ((ih hyp ht).trans hle)"
    new = "exact add_le_add (logCharge_le n hn) ((ih y T hyp ht).trans hle)"
    if draft.count(old) != 1:
        raise RuntimeError("t20_chunk_upper recursive call did not match")
    draft = draft.replace(old, new)

    old = r'''  have hmod : Nat.ModEq 8 (3^16*r.t) 1 := by
    rw [← hEq,ha,Nat.mul_assoc]
    exact Nat.modulus_mul_add'''
    new = r'''  have hmod : Nat.ModEq 8 (3 ^ 16 * r.t) 1 := by
    rw [← hEq, ha, Nat.mul_assoc]
    unfold Nat.ModEq
    simp [Nat.add_mod, Nat.mul_mod]'''
    if draft.count(old) != 1:
        raise RuntimeError("t20_k16_false ModEq block did not match")
    draft = draft.replace(old, new)

    return draft
