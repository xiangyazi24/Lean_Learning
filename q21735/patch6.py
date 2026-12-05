from __future__ import annotations


def replace_decl(source: str, start: str, end: str, replacement: str) -> str:
    i = source.index(start)
    j = source.index(end, i)
    return source[:i] + replacement.rstrip() + "\n\n" + source[j:]


def apply(draft: str) -> str:
    marker = "lemma child20_tail (p : ℕ)"
    prefix = r'''noncomputable def child20Pow100 : ℝ := (2 : ℝ) ^ 100

'''
    if draft.count(marker) != 1:
        raise RuntimeError("child20_tail marker did not match")
    draft = draft.replace(marker, prefix + marker)

    old = r'''lemma child20_tail (p : ℕ) (hp : 53715833 ≤ p) (L : ℝ)
    (hL : L ≤ 20/(2:ℝ)^(p/17200)) :
    L < 1/((2:ℝ)^100*(p:ℝ)^75) := by'''
    new = r'''lemma child20_tail (p : ℕ) (hp : 53715833 ≤ p) (L : ℝ)
    (hL : L ≤ 20 / (2 : ℝ) ^ (p / 17200)) :
    L < 1 / (child20Pow100 * (p : ℝ) ^ 75) := by'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_tail header did not match")
    draft = draft.replace(old, new)

    old = r'''  have hden' : (0:ℝ) < (2:ℝ)^100*(p:ℝ)^75 := mul_pos (pow_pos (by norm_num) _) (pow_pos hpR _)
  apply lt_of_le_of_lt (hL.trans (div_le_div_of_nonneg_right (by norm_num : (20:ℝ)≤32) hden.le))
  apply (div_lt_div_iff₀ hden hden').2
  simpa only [mul_assoc, one_mul] using hcross'''
    new = r'''  have hpow100R : (0 : ℝ) < child20Pow100 := by
    unfold child20Pow100
    exact pow_pos (by norm_num) _
  have hden' : (0 : ℝ) < child20Pow100 * (p : ℝ) ^ 75 :=
    mul_pos hpow100R (pow_pos hpR _)
  apply lt_of_le_of_lt
    (hL.trans (div_le_div_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 32) hden.le))
  apply (div_lt_div_iff₀ hden hden').2
  unfold child20Pow100
  simpa only [mul_assoc, one_mul] using hcross'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_tail denominator block did not match")
    draft = draft.replace(old, new)

    old = r'''    (hsep : (1:ℝ)/(2^100*(p:ℝ)^75) <
      |(H:ℝ)*Real.log 2-(p:ℝ)*Real.log 3|) : p<10590737 := by'''
    new = r'''    (hsep : (1 : ℝ) / (child20Pow100 * (p : ℝ) ^ 75) <
      |(H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3|) :
    p < 10590737 := by'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_no_large hsep header did not match")
    draft = draft.replace(old, new)

    old = r'''  change (1:ℝ)/(2^100*(p:ℝ)^75)<|child18Gap H p| at hsep'''
    new = r'''  change (1 : ℝ) / (child20Pow100 * (p : ℝ) ^ 75) <
    |child18Gap H p| at hsep'''
    if draft.count(old) != 1:
        raise RuntimeError("child20_no_large hsep change did not match")
    draft = draft.replace(old, new)

    final_marker = "open CycleMinima in\ntheorem syracuse_rotated_baseline_nondivisibility_exactly_20_minima_core"
    if draft.count(final_marker) != 1:
        raise RuntimeError("final theorem marker did not match")
    draft = draft.replace(
        final_marker,
        r'''open CycleMinima in
theorem syracuse_rotated_baseline_nondivisibility_exactly_20_minima_core_aux
    (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hTwenty : (w.filter (fun a => 2 ≤ a)).length = 20)
    (hsep : ∀ u v : ℕ, 0 < u → 0 < v →
      (1 : ℝ) / (child20Pow100 * (v : ℝ) ^ 75) <
        |(u : ℝ) * Real.log 2 - (v : ℝ) * Real.log 3|) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by'''
    )

    # The replacement above leaves the old theorem body immediately after `:= by`.
    # Rename the original final theorem body terminator into a wrapper appended after it.
    wrapper = r'''

open CycleMinima in
theorem syracuse_rotated_baseline_nondivisibility_exactly_20_minima_core
    (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hTwenty : (w.filter (fun a => 2 ≤ a)).length = 20)
    (hsep : ∀ u v : ℕ, 0 < u → 0 < v →
      (1 : ℝ) / (2 ^ 100 * (v : ℝ) ^ 75) <
        |(u : ℝ) * Real.log 2 - (v : ℝ) * Real.log 3|) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  apply syracuse_rotated_baseline_nondivisibility_exactly_20_minima_core_aux
    w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget
    hrotatedBaseline hTwenty
  intro u v hu hv
  simpa only [child20Pow100] using hsep u v hu hv
'''
    draft = draft.rstrip() + wrapper
    return draft
