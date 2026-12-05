from __future__ import annotations

import re


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    old = r'''lemma child20_tail_base_zero :
    (107 + 75 * (26 + 0 + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + 0) :=
  Nat.le_of_ble_eq_true rfl'''
    new = r'''lemma child20_tail_base_zero :
    (107 + 75 * (26 + 0 + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + 0) := by
  change 36670400 ≤ 67108864
  exact Nat.le_of_ble_eq_true rfl'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_tail_base_zero did not match")
    draft = draft.replace(old, new)

    marker = "lemma t20_row_congr (k e a z m c q : ℕ)"
    helper = r'''lemma t20_clock_modulus_bound (l e m q : ℕ)
    (he : 1 ≤ e) (hm : 35 ≤ l + m) (hlq : q + l ≤ 36) :
    q ≤ e + m := by
  omega

lemma t20_clock_modulus_bound_exact (l e m q : ℕ)
    (hm : 35 ≤ l + m) (hlq : q + l ≤ e + 35) :
    q ≤ e + m := by
  omega

'''
    if draft.count(marker) != 1:
        raise RuntimeError("t20_row_congr marker did not match")
    draft = draft.replace(marker, helper + marker)

    pattern = re.compile(
        r"t20_row_congr (\d+) e a z m c (\d+) hEq hZ \(by omega\)"
    )

    def repl(match: re.Match[str]) -> str:
        l = int(match.group(1))
        q = int(match.group(2))
        if q + l > 36:
            raise RuntimeError(f"variable-e modulus bound too large: l={l}, q={q}")
        return (
            f"t20_row_congr {l} e a z m c {q} hEq hZ "
            f"(t20_clock_modulus_bound {l} e m {q} he hm "
            f"(Nat.le_of_ble_eq_true rfl))"
        )

    draft, count = pattern.subn(repl, draft)
    if count < 20:
        raise RuntimeError(f"expected at least 20 first clock bounds, found {count}")

    old = "t20_row_congr 14 2 a z m c 23 hEq hZ (by omega)"
    new = (
        "t20_row_congr 14 2 a z m c 23 hEq hZ "
        "(t20_clock_modulus_bound_exact 14 2 m 23 hm "
        "(Nat.le_of_ble_eq_true rfl))"
    )
    if draft.count(old) != 1:
        raise RuntimeError("second l=14 modulus bound did not match")
    draft = draft.replace(old, new)

    old = "have hd : S.ss.Nodup := S.perm.nodup_iff.mpr (by simp)"
    new = "have hd : S.ss.Nodup := S.perm.nodup_iff.mpr (List.nodup_range 20)"
    if draft.count(old) != 1:
        raise RuntimeError("Run20Rank.idx_inj Nodup proof did not match")
    draft = draft.replace(old, new)

    draft = replace_decl(
        draft,
        "lemma large_budget (S : Run20Rank D)",
        "lemma small_min",
        r'''lemma large_budget (S : Run20Rank D) (hp : 381074 ≤ D.p) :
    D.L < 1 / (2 : ℝ) ^ 26 + 19 / (2 : ℝ) ^ 38 := by
  have hpR : (381074 : ℝ) ≤ D.p := by exact_mod_cast hp
  have hcap0 : geomCapacity growthRatio (20 - 0) ≤ (17200 : ℝ) := by
    norm_num [geomCapacity, growthRatio]
  have hclosed0 :
      (108 : ℝ) + ((0 : ℝ) + 17200) * 22 < 381074 := by
    norm_num
  have harg0 :
      (108 : ℝ) + ((0 : ℝ) + 17200) * 22 < (D.p : ℝ) :=
    hclosed0.trans_le hpR
  have h0 := S.rank_gt 0 (by decide) 22 17200 hcap0 harg0
  have hcap1 : geomCapacity growthRatio (20 - 1) ≤ (11000 : ℝ) := by
    norm_num [geomCapacity, growthRatio]
  have hclosed1 :
      (108 : ℝ) + ((1 : ℝ) + 11000) * 34 < 381074 := by
    norm_num
  have harg1 :
      (108 : ℝ) + ((1 : ℝ) + 11000) * 34 < (D.p : ℝ) :=
    hclosed1.trans_le hpR
  have h1 := S.rank_gt 1 (by decide) 34 11000 hcap1 harg1
  have h0' : (26 : ℝ) < D.u (S.idx 0) := by
    have h := (D.v_bounds (S.idx 0)).1
    linarith only [h, h0]
  have htail (j : ℕ) (hj : 1 ≤ j) (hj' : j < 20) :
      (38 : ℝ) < D.u (S.idx j) := by
    have h := S.mono 1 j hj hj'
    have hu := (D.v_bounds (S.idx j)).1
    linarith only [h, h1, hu]
  have hh := D.mass_recip
  rw [← S.sum_eq D.recip, show 20 = 19 + 1 by decide,
    Finset.sum_range_succ'] at hh
  have hrec := D.recip_height (S.idx 0) 26 h0'
  have ht :
      (∑ j ∈ Finset.range 19, D.recip (S.idx (j + 1))) ≤
        19 / (2 : ℝ) ^ 38 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 19, (1 / (2 : ℝ) ^ 38) :=
        Finset.sum_le_sum (fun j hj => D.recip_height _ 38
          (htail _ (by omega) (by
            have hmem := Finset.mem_range.mp hj
            omega)))
      _ = _ := by simp [div_eq_mul_inv]
  linarith only [hh, hrec, ht]''',
    )

    draft = replace_decl(
        draft,
        "lemma nonadjacent_false (D : Run20Data)",
        "lemma adjacent",
        r'''lemma nonadjacent_false (D : Run20Data) (hp : 190537 ≤ D.p)
    (i a : ℕ) (h1 : 2 ≤ a) (h2 : a ≤ 18)
    (hi : (D.row i).n + 1 < 4000000000)
    (hj : (D.row (i + a)).n + 1 < 4000000000) :
    False := by
  have hu : D.u i < 639 / 20 := t20_low_height _ hi
  have hu' : D.u (i + a) < 639 / 20 := t20_low_height _ hj
  have hv : D.v i ≤ 559 / 20 := by
    have h := (D.v_bounds i).1
    linarith only [h, hu]
  have hv' : D.v (i + a) ≤ 559 / 20 := by
    have h := (D.v_bounds (i + a)).1
    linarith only [h, hu']
  have hsum := D.sum_k i
  rw [show 20 = a + (20 - a) by omega, Finset.sum_range_add] at hsum
  have hsum' :
      (∑ j ∈ Finset.range a, ((D.row (i + j)).k : ℝ)) +
      (∑ j ∈ Finset.range (20 - a), ((D.row (i + a + j)).k : ℝ)) =
        (D.p : ℝ) := by
    simpa only [Nat.add_assoc] using hsum
  have ha := D.arc i a
  have hb := D.arc (i + a) (20 - a)
  rw [Nat.cast_sub (by omega : a ≤ 20)] at hb
  have hna := geomCapacity_nonneg growthRatio (by norm_num [growthRatio]) a
  have hnb := geomCapacity_nonneg growthRatio (by norm_num [growthRatio]) (20 - a)
  have ha' := mul_le_mul_of_nonneg_left hv hna
  have hb' := mul_le_mul_of_nonneg_left hv' hnb
  have hg := mul_le_mul_of_nonneg_right (t20_arc_geom a h1 h2)
    (by norm_num : (0 : ℝ) ≤ 559 / 20)
  have hupper : (D.p : ℝ) ≤
      (6810 + 1 + growthRatio) * (559 / 20 : ℝ) := by
    calc
      (D.p : ℝ) =
          (∑ j ∈ Finset.range a, ((D.row (i + j)).k : ℝ)) +
          (∑ j ∈ Finset.range (20 - a),
            ((D.row (i + a + j)).k : ℝ)) := hsum'.symm
      _ ≤ geomCapacity growthRatio a * D.v i +
          geomCapacity growthRatio (20 - a) * D.v (i + a) :=
        add_le_add ha hb
      _ ≤ geomCapacity growthRatio a * (559 / 20 : ℝ) +
          geomCapacity growthRatio (20 - a) * (559 / 20 : ℝ) :=
        add_le_add ha' hb'
      _ = (geomCapacity growthRatio a +
          geomCapacity growthRatio (20 - a)) * (559 / 20 : ℝ) := by
        ring
      _ ≤ (6810 + 1 + growthRatio) * (559 / 20 : ℝ) := hg
  have hclosed :
      (6810 + 1 + growthRatio) * (559 / 20 : ℝ) < 190537 := by
    norm_num [growthRatio]
  have hpR : (190537 : ℝ) ≤ D.p := by exact_mod_cast hp
  exact (not_lt_of_ge hpR) (hupper.trans_lt hclosed)''',
    )

    return draft
