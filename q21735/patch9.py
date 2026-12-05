from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    old = r'''lemma child20_tail_base_zero :
    (107 + 75 * (26 + 0 + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + 0) := by
  change 36670400 ≤ 67108864
  exact Nat.le_of_ble_eq_true rfl'''
    new = r'''lemma child20_tail_base_zero :
    (107 + 75 * (26 + 0 + 1)) * 17200 ≤ (2 : ℕ) ^ (26 + 0) := by
  change 36670400 ≤ 67108864
  omega'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_tail_base_zero replacement did not match")
    draft = draft.replace(old, new)

    old = "have hd : S.ss.Nodup := S.perm.nodup_iff.mpr (List.nodup_range 20)"
    new = "have hd : S.ss.Nodup := S.perm.nodup_iff.mpr List.nodup_range"
    if draft.count(old) != 1:
        raise RuntimeError("idx_inj nodup replacement did not match")
    draft = draft.replace(old, new)

    marker = "lemma t20_last_low_length_14 (e a z m c : ℕ)"
    helpers = r'''lemma t20_length14_a_bound (a : ℕ)
    (hY : 16384 * a < 1073741824) : a < 65536 := by
  omega

lemma t20_length14_e_bound (e : ℕ)
    (hE : 306000 * e + 596394 ≤ 179000 * 14) : e ≤ 6 := by
  omega

'''
    if draft.count(marker) != 1:
        raise RuntimeError("length14 marker did not match")
    draft = draft.replace(marker, helpers + marker)

    draft = replace_decl(
        draft,
        marker,
        "lemma t20_last_low_length_15",
        r'''lemma t20_last_low_length_14 (e a z m c : ℕ)
    (he : 1 ≤ e) (ha : 0 < a) (hm : 35 ≤ 14 + m)
    (hE : 306000 * e + 596394 ≤ 179000 * 14)
    (hY : (2 : ℕ) ^ 14 * a < 1073741824)
    (hEq : (2 : ℕ) ^ e * z + 1 = 3 ^ 14 * a)
    (hZ : z + 1 = 2 ^ m * c) :
    (14 : ℕ) = 19 ∧ e = 5 ∧ a = 1523 := by
  have hq : 22 ≤ e + m :=
    t20_clock_modulus_bound 14 e m 22 he hm (Nat.le_of_ble_eq_true rfl)
  have hsmall := t20_row_congr 14 e a z m c 22 hEq hZ hq
  change 16384 * a < 1073741824 at hY
  change Nat.ModEq 4194304 (4782969 * a + 2 ^ e) 1 at hsmall
  have hb : a < 65536 := t20_length14_a_bound a hY
  have he' : e ≤ 6 := t20_length14_e_bound e hE
  have heq : e = 2 := t20_prefix_14 a e ha hb he he' hsmall
  subst e
  have hq2 : 23 ≤ 2 + m :=
    t20_clock_modulus_bound_exact 14 2 m 23 hm (Nat.le_of_ble_eq_true rfl)
  have hc := t20_row_congr 14 2 a z m c 23 hEq hZ hq2
  change Nat.ModEq 8388608 (4782969 * a + 4) 1 at hc
  have ha8 : a < 8388608 :=
    hb.trans (Nat.le_of_ble_eq_true rfl)
  have haddr := t20_residue_eq 4782969 8388608 4 a 4162469
    (by norm_num) ha8 (by norm_num) hc (by norm_num [Nat.ModEq])
  clear hEq hZ hsmall hc hq hq2
  omega''',
    )

    old0 = r'''  have harg0 :
      (108 : ℝ) + ((0 : ℝ) + 17200) * 22 < (D.p : ℝ) :=
    hclosed0.trans_le hpR
  have h0 := S.rank_gt 0 (by decide) 22 17200 hcap0 harg0'''
    new0 = r'''  have harg0 :
      (108 : ℝ) + (((0 : ℕ) : ℝ) + 17200) * 22 < (D.p : ℝ) := by
    norm_num
    exact hclosed0.trans_le hpR
  have h0 := S.rank_gt 0 (by decide) 22 17200 hcap0 harg0'''
    if draft.count(old0) != 1:
        raise RuntimeError("large_budget harg0 replacement did not match")
    draft = draft.replace(old0, new0)

    old1 = r'''  have harg1 :
      (108 : ℝ) + ((1 : ℝ) + 11000) * 34 < (D.p : ℝ) :=
    hclosed1.trans_le hpR
  have h1 := S.rank_gt 1 (by decide) 34 11000 hcap1 harg1'''
    new1 = r'''  have harg1 :
      (108 : ℝ) + (((1 : ℕ) : ℝ) + 11000) * 34 < (D.p : ℝ) := by
    norm_num
    exact hclosed1.trans_le hpR
  have h1 := S.rank_gt 1 (by decide) 34 11000 hcap1 harg1'''
    if draft.count(old1) != 1:
        raise RuntimeError("large_budget harg1 replacement did not match")
    draft = draft.replace(old1, new1)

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
      (6810 + 1 + growthRatio) * (559 / 20 : ℝ) + 108 := by
    calc
      (D.p : ℝ) =
          (∑ j ∈ Finset.range a, ((D.row (i + j)).k : ℝ)) +
          (∑ j ∈ Finset.range (20 - a),
            ((D.row (i + a + j)).k : ℝ)) := hsum'.symm
      _ ≤ (geomCapacity growthRatio a * D.v i + (a : ℝ) * (27 / 5)) +
          (geomCapacity growthRatio (20 - a) * D.v (i + a) +
            ((20 - a : ℕ) : ℝ) * (27 / 5)) := add_le_add ha hb
      _ ≤ (geomCapacity growthRatio a * (559 / 20 : ℝ) +
            (a : ℝ) * (27 / 5)) +
          (geomCapacity growthRatio (20 - a) * (559 / 20 : ℝ) +
            ((20 - a : ℕ) : ℝ) * (27 / 5)) :=
        add_le_add (add_le_add_right ha' _) (add_le_add_right hb' _)
      _ = (geomCapacity growthRatio a + geomCapacity growthRatio (20 - a)) *
            (559 / 20 : ℝ) + 20 * (27 / 5 : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ 20)]
        ring
      _ ≤ (6810 + 1 + growthRatio) * (559 / 20 : ℝ) +
            20 * (27 / 5 : ℝ) := add_le_add_right hg _
      _ = (6810 + 1 + growthRatio) * (559 / 20 : ℝ) + 108 := by
        norm_num
  have hclosed :
      (6810 + 1 + growthRatio) * (559 / 20 : ℝ) + 108 < 190537 := by
    norm_num [growthRatio]
  have hpR : (190537 : ℝ) ≤ D.p := by exact_mod_cast hp
  exact (not_lt_of_ge hpR) (hupper.trans_lt hclosed)''',
    )

    return draft
