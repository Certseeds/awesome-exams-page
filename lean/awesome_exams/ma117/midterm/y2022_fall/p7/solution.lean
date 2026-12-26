module

public import awesome_exams.ma117.midterm.y2022_fall.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p7

open Filter Topology MeasureTheory

public section

private lemma f7_hasDerivAt (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt f7 (x ^ 2 * (x - 3) / (2 * (x - 1) ^ 3)) x := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hnum : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const 1
  have hden : HasDerivAt (fun y : ℝ => 2 * (y - 1) ^ 2) (4 * (x - 1)) x := by
    have h := (hsub.pow 2).const_mul 2
    convert h using 1
    ring
  have hden_ne : 2 * (x - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hx1)
  have hquot := hnum.fun_div hden hden_ne
  unfold f7
  convert hquot using 1
  field_simp [hx1]
  ring

private lemma f7_deriv_eq (x : ℝ) (hx : x ≠ 1) :
    deriv f7 x = x ^ 2 * (x - 3) / (2 * (x - 1) ^ 3) :=
  (f7_hasDerivAt x hx).deriv

private lemma f7_deriv_formula_hasDerivAt (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt (fun y : ℝ => y ^ 2 * (y - 3) / (2 * (y - 1) ^ 3))
      (3 * x / (x - 1) ^ 4) x := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hnum : HasDerivAt (fun y : ℝ => y ^ 3 - 3 * y ^ 2) (3 * x ^ 2 - 6 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul 3
      convert h using 1
      ring
    have h := h1.sub h2
    have hfun : ((fun y : ℝ => y ^ 3) - (fun y : ℝ => 3 * y ^ 2)) =
        fun y : ℝ => y ^ 3 - 3 * y ^ 2 := by
      funext y
      simp
    rw [hfun] at h
    exact h
  have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const 1
  have hden : HasDerivAt (fun y : ℝ => 2 * (y - 1) ^ 3) (6 * (x - 1) ^ 2) x := by
    have h := (hsub.pow 3).const_mul 2
    convert h using 1
    ring
  have hden_ne : 2 * (x - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hx1)
  have hquot := hnum.fun_div hden hden_ne
  have hfun : (fun y : ℝ => y ^ 2 * (y - 3) / (2 * (y - 1) ^ 3)) =
      fun y : ℝ => (y ^ 3 - 3 * y ^ 2) / (2 * (y - 1) ^ 3) := by
    funext y
    ring
  rw [hfun]
  convert hquot using 1
  field_simp [hx1]
  ring

private lemma f7_deriv_deriv_eq (x : ℝ) (hx : x ≠ 1) :
    deriv (deriv f7) x = 3 * x / (x - 1) ^ 4 := by
  have heq : deriv f7 =ᶠ[𝓝 x]
      fun y : ℝ => y ^ 2 * (y - 3) / (2 * (y - 1) ^ 3) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact f7_deriv_eq y hy
  exact ((f7_deriv_formula_hasDerivAt x hx).congr_of_eventuallyEq heq).deriv

private lemma f7_isLocalMin_three : IsLocalMin f7 (3 : ℝ) := by
  have hd3 : HasDerivAt f7 0 3 := by
    have h := f7_hasDerivAt 3 (by norm_num)
    convert h using 1
    norm_num
  have hdd3 : deriv (deriv f7) 3 = 3 * (3 : ℝ) / (3 - 1) ^ 4 :=
    f7_deriv_deriv_eq 3 (by norm_num)
  have hpos3 : 0 < deriv (deriv f7) 3 := by
    rw [hdd3]
    norm_num
  exact isLocalMin_of_deriv_deriv_pos hpos3 hd3.deriv hd3.continuousAt

private lemma f7_not_localMax_zero : ¬ IsLocalMax f7 (0 : ℝ) := by
  intro h
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), f7 y ≤ f7 0 := by
    simpa [IsLocalMax, IsMaxFilter] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let y : ℝ := min (ε / 2) (1 / 2)
  have hypos : 0 < y := lt_min (by linarith) (by norm_num)
  have hy_le_half : y ≤ 1 / 2 := min_le_right _ _
  have hy_le_eps : y ≤ ε / 2 := min_le_left _ _
  have hdist : dist y 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hypos]
    linarith
  have hval0 : f7 0 = 0 := by norm_num [f7]
  have hyval : 0 < f7 y := by
    unfold f7
    have hy3 : 0 < y ^ 3 := pow_pos hypos 3
    have hden : 0 < 2 * (y - 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith : y - 1 ≠ 0))
    exact div_pos hy3 hden
  have hle : f7 y ≤ f7 0 := hball hdist
  rw [hval0] at hle
  linarith

private lemma f7_not_localMax_one : ¬ IsLocalMax f7 (1 : ℝ) := by
  intro h
  have hev : ∀ᶠ y in 𝓝 (1 : ℝ), f7 y ≤ f7 1 := by
    simpa [IsLocalMax, IsMaxFilter] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let y : ℝ := 1 + ε / 2
  have hy1 : 1 < y := by dsimp [y]; linarith
  have hdist : dist y 1 < ε := by
    rw [Real.dist_eq]
    have hy : y - 1 = ε / 2 := by dsimp [y]; ring
    rw [hy, abs_of_pos (by linarith)]
    linarith
  have hval1 : f7 1 = 0 := by norm_num [f7]
  have hypos : 0 < f7 y := by
    unfold f7
    have hy3 : 0 < y ^ 3 := pow_pos (by linarith) 3
    have hden : 0 < 2 * (y - 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith : y - 1 ≠ 0))
    exact div_pos hy3 hden
  have hle : f7 y ≤ f7 1 := hball hdist
  rw [hval1] at hle
  linarith

private lemma f7_not_localMax_three : ¬ IsLocalMax f7 (3 : ℝ) := by
  intro h
  have hev : ∀ᶠ y in 𝓝 (3 : ℝ), f7 y ≤ f7 3 := by
    simpa [IsLocalMax, IsMaxFilter] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (ε / 2) (1 / 2)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  let y : ℝ := 3 - t
  have hy_gt_two : 2 < y := by
    have ht_le : t ≤ 1 / 2 := min_le_right _ _
    dsimp [y]
    linarith
  have hy_lt_three : y < 3 := by dsimp [y]; linarith
  have hdist : dist y 3 < ε := by
    rw [Real.dist_eq]
    have hy : y - 3 = -t := by dsimp [y]; ring
    rw [hy, abs_neg, abs_of_pos htpos]
    have ht_le : t ≤ ε / 2 := min_le_left _ _
    linarith
  have hdiff : f7 y - f7 3 = (y - 3) ^ 2 * (4 * y - 3) / (8 * (y - 1) ^ 2) := by
    unfold f7
    field_simp [show y - 1 ≠ 0 by linarith, show (3 : ℝ) - 1 ≠ 0 by norm_num]
    ring
  have hpos : 0 < f7 y - f7 3 := by
    rw [hdiff]
    exact div_pos
      (mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith)))
  have hle : f7 y ≤ f7 3 := hball hdist
  linarith

private lemma f7_no_localMax : ¬ ∃ x : ℝ, IsLocalMax f7 x := by
  rintro ⟨x, hxmax⟩
  by_cases hx1 : x = 1
  · subst x
    exact f7_not_localMax_one hxmax
  · have hd : deriv f7 x = 0 := hxmax.deriv_eq_zero
    rw [f7_deriv_eq x hx1] at hd
    have hden : 2 * (x - 1) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hx1))
    rcases (div_eq_zero_iff.mp hd) with hnum | hden0
    · rcases mul_eq_zero.mp hnum with hx2 | hx3
      · have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
        subst x
        exact f7_not_localMax_zero hxmax
      · have hx3' : x = 3 := by linarith
        subst x
        exact f7_not_localMax_three hxmax
    · exact (hden hden0).elim

private lemma f7_eq_linear_add_rem (x : ℝ) (hx : x ≠ 1) :
    f7 x = x / 2 + 1 + (3 * x - 2) / (2 * (x - 1) ^ 2) := by
  unfold f7
  field_simp [sub_ne_zero.mpr hx]
  ring

private lemma f7_rem_tendsto_zero {l : Filter ℝ}
    (hinv : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0))
    (hne0 : ∀ᶠ x in l, x ≠ 0) (hne1 : ∀ᶠ x in l, x ≠ 1) :
    Tendsto (fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2)) l (𝓝 0) := by
  have hrewrite : (fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2)) =ᶠ[l]
      fun x : ℝ => (3 * x⁻¹ - 2 * (x⁻¹) ^ 2) / (2 * (1 - x⁻¹) ^ 2) := by
    filter_upwards [hne0, hne1] with x hx0 hx1
    field_simp [hx0, hx1]
  have hnum : Tendsto (fun x : ℝ => 3 * x⁻¹ - 2 * (x⁻¹) ^ 2) l (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 3 * x⁻¹) l (𝓝 (3 * 0)) := hinv.const_mul 3
    have h2 : Tendsto (fun x : ℝ => 2 * (x⁻¹) ^ 2) l (𝓝 (2 * (0 : ℝ) ^ 2)) := by
      have hsq : Tendsto (fun x : ℝ => (x⁻¹) ^ 2) l (𝓝 ((0 : ℝ) ^ 2)) := hinv.pow 2
      exact hsq.const_mul 2
    have h := h1.sub h2
    have hlim : 3 * (0 : ℝ) - 2 * (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hlim] at h
    exact h
  have hden : Tendsto (fun x : ℝ => 2 * (1 - x⁻¹) ^ 2) l (𝓝 2) := by
    have hshift : Tendsto (fun x : ℝ => 1 - x⁻¹) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hsq : Tendsto (fun x : ℝ => (1 - x⁻¹) ^ 2) l (𝓝 ((1 - (0 : ℝ)) ^ 2)) :=
      hshift.pow 2
    have h := hsq.const_mul 2
    have hlim : 2 * (1 - (0 : ℝ)) ^ 2 = 2 := by norm_num
    rw [hlim] at h
    exact h
  have hquot : Tendsto (fun x : ℝ => (3 * x⁻¹ - 2 * (x⁻¹) ^ 2) / (2 * (1 - x⁻¹) ^ 2))
      l (𝓝 (0 / 2)) :=
    hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
  have hquot0 : Tendsto (fun x : ℝ => (3 * x⁻¹ - 2 * (x⁻¹) ^ 2) / (2 * (1 - x⁻¹) ^ 2))
      l (𝓝 0) := by
    have hlim : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hlim] at hquot
    exact hquot
  exact Tendsto.congr' hrewrite.symm hquot0

private lemma f7_rem_tendsto_zero_atTop :
    Tendsto (fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2)) atTop (𝓝 0) :=
  f7_rem_tendsto_zero (tendsto_inv_atTop_zero) (Filter.eventually_ne_atTop 0)
    (Filter.eventually_ne_atTop 1)

private lemma f7_rem_tendsto_zero_atBot :
    Tendsto (fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2)) atBot (𝓝 0) :=
  f7_rem_tendsto_zero (tendsto_inv_atBot_zero) (Filter.eventually_ne_atBot 0)
    (Filter.eventually_ne_atBot 1)

private lemma f7_shift_right :
    Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => x - 1) := by fun_prop
    have h := hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx])

private lemma f7_shift_left :
    Tendsto (fun x : ℝ => x - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => x - 1) := by fun_prop
    have h := hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp hx])

private lemma f7_tendsto_nhdsGT_one : Tendsto f7 (𝓝[>] (1 : ℝ)) atTop := by
  have hF : Tendsto (fun x : ℝ => (x - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp f7_shift_right
  have hFsq : Tendsto (fun x : ℝ => ((x - 1)⁻¹) ^ 2) (𝓝[>] (1 : ℝ)) atTop :=
    hF.atTop_pow₀ (by norm_num : (2 : ℕ) ≠ 0)
  have hg : Tendsto (fun x : ℝ => x ^ 3 / 2) (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2)) := by
    have hcont : Continuous (fun x : ℝ => x ^ 3 / 2) := by fun_prop
    have h := hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at h
    exact h
  have hprod : Tendsto (fun x : ℝ => ((x - 1)⁻¹) ^ 2 * (x ^ 3 / 2))
      (𝓝[>] (1 : ℝ)) atTop :=
    hFsq.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hg
  have heq : f7 =ᶠ[𝓝[>] (1 : ℝ)]
      fun x : ℝ => ((x - 1)⁻¹) ^ 2 * (x ^ 3 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    unfold f7
    field_simp [hx1]
  exact Tendsto.congr' heq.symm hprod

private lemma f7_tendsto_nhdsLT_one : Tendsto f7 (𝓝[<] (1 : ℝ)) atTop := by
  have hF : Tendsto (fun x : ℝ => (x - 1)⁻¹) (𝓝[<] (1 : ℝ)) atBot :=
    tendsto_inv_nhdsLT_zero.comp f7_shift_left
  have hFabs : Tendsto (fun x : ℝ => |(x - 1)⁻¹|) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp hF
  have hFsq_abs : Tendsto (fun x : ℝ => |(x - 1)⁻¹| * |(x - 1)⁻¹|)
      (𝓝[<] (1 : ℝ)) atTop :=
    hFabs.atTop_mul_atTop₀ hFabs
  have hFsq : Tendsto (fun x : ℝ => ((x - 1)⁻¹) ^ 2) (𝓝[<] (1 : ℝ)) atTop := by
    have h := hFsq_abs
    convert h using 1
    funext x
    rw [← sq_abs ((x - 1)⁻¹), sq]
  have hg : Tendsto (fun x : ℝ => x ^ 3 / 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) := by
    have hcont : Continuous (fun x : ℝ => x ^ 3 / 2) := by fun_prop
    have h := hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at h
    exact h
  have hprod : Tendsto (fun x : ℝ => ((x - 1)⁻¹) ^ 2 * (x ^ 3 / 2))
      (𝓝[<] (1 : ℝ)) atTop :=
    hFsq.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hg
  have heq : f7 =ᶠ[𝓝[<] (1 : ℝ)]
      fun x : ℝ => ((x - 1)⁻¹) ^ 2 * (x ^ 3 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx)
    unfold f7
    field_simp [hx1]
  exact Tendsto.congr' heq.symm hprod

private lemma f7_tendsto_atTop_atTop : Tendsto f7 atTop atTop := by
  have hlin : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
    simpa using (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [Filter.eventually_ne_atTop (1 : ℝ),
    f7_rem_tendsto_zero_atTop.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
    with x hx1 hx2
  have hid := f7_eq_linear_add_rem x hx1
  linarith

private lemma f7_tendsto_atBot_atBot : Tendsto f7 atBot atBot := by
  have hlin : Tendsto (fun x : ℝ => x / 2 + 2) atBot atBot := by
    have h : Tendsto (fun x : ℝ => x / 2) atBot atBot := by
      simpa using (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using tendsto_atBot_add_const_right atBot (2 : ℝ) h
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [Filter.eventually_ne_atBot (1 : ℝ),
    f7_rem_tendsto_zero_atBot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx1 hx2
  have hid := f7_eq_linear_add_rem x hx1
  linarith

private lemma f7_no_horizontal_atTop :
    ¬ ∃ L : ℝ, Tendsto f7 atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop f7_tendsto_atTop_atTop L hL

private lemma f7_no_horizontal_atBot :
    ¬ ∃ L : ℝ, Tendsto f7 atBot (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atBot f7_tendsto_atBot_atBot L hL

private lemma f7_oblique_atTop :
    Tendsto (fun x : ℝ => f7 x - (x / 2 + 1)) atTop (𝓝 0) := by
  have heq : (fun x : ℝ => f7 x - (x / 2 + 1)) =ᶠ[atTop]
      fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2) := by
    filter_upwards [Filter.eventually_ne_atTop (1 : ℝ)] with x hx
    linarith [f7_eq_linear_add_rem x hx]
  exact Tendsto.congr' heq.symm f7_rem_tendsto_zero_atTop

private lemma f7_oblique_atBot :
    Tendsto (fun x : ℝ => f7 x - (x / 2 + 1)) atBot (𝓝 0) := by
  have heq : (fun x : ℝ => f7 x - (x / 2 + 1)) =ᶠ[atBot]
      fun x : ℝ => (3 * x - 2) / (2 * (x - 1) ^ 2) := by
    filter_upwards [Filter.eventually_ne_atBot (1 : ℝ)] with x hx
    linarith [f7_eq_linear_add_rem x hx]
  exact Tendsto.congr' heq.symm f7_rem_tendsto_zero_atBot

theorem p7_1 : p7_1_stmt := by
  unfold p7_1_stmt
  refine ⟨f7_isLocalMin_three, ?_, f7_no_localMax, ?_, ?_, ?_⟩
  · norm_num [f7]
  · rw [f7_deriv_eq 0 (by norm_num)]
    norm_num
  · intro x hx
    have hxneg : x < 0 := Set.mem_Iio.mp hx
    have hx1 : x ≠ 1 := by linarith
    rw [f7_deriv_deriv_eq x hx1]
    have hden : 0 < (x - 1) ^ 4 := by
      have hne : x - 1 ≠ 0 := by linarith
      positivity
    exact div_neg_of_neg_of_pos (by linarith) hden
  · intro x hx hx1
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [f7_deriv_deriv_eq x hx1]
    have hden : 0 < (x - 1) ^ 4 := by
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      positivity
    exact div_pos (by linarith) hden

theorem p7_2 : p7_2_stmt := by
  unfold p7_2_stmt
  exact ⟨f7_tendsto_nhdsGT_one, f7_tendsto_nhdsLT_one,
    f7_no_horizontal_atTop, f7_no_horizontal_atBot,
    f7_oblique_atTop, f7_oblique_atBot⟩

end

end awesome_exams.ma117.midterm.y2022_fall.p7
