module

public import awesome_exams.ma117.final.y2023_fall.p4.statement
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p4

open Filter Set
open scoped Topology

public section

private lemma sq_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  convert h using 1
  norm_num

private lemma f4_hasDerivAt (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt f4 (1 / 2 - 2 / x ^ 2) x := by
  have hsq := sq_hasDerivAt x
  have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + 4) (2 * x) x := by
    have h := hsq.add_const 4
    convert h using 1
  have hden : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    have h := (hasDerivAt_id' x).const_mul 2
    convert h using 1
    norm_num
  have hden_ne : (fun y : ℝ => 2 * y) x ≠ 0 := by simp [hx]
  have hq := hnum.div hden hden_ne
  convert hq using 1
  · funext y
    simp [f4]
  · field_simp [hx]
    ring

private lemma f4_deriv_eq (x : ℝ) (hx : x ≠ 0) :
    deriv f4 x = 1 / 2 - 2 / x ^ 2 :=
  (f4_hasDerivAt x hx).deriv

private lemma f4_second_hasDerivAt (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / 2 - 2 / y ^ 2) (4 / x ^ 3) x := by
  have hsq := sq_hasDerivAt x
  have h2const : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have hdiv : HasDerivAt (fun y : ℝ => (2 : ℝ) / y ^ 2)
      ((0 * x ^ 2 - 2 * (2 * x)) / (x ^ 2) ^ 2) x :=
    h2const.div hsq (pow_ne_zero 2 hx)
  have hhalf : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 x := hasDerivAt_const x (1 / 2)
  have h := hhalf.sub hdiv
  convert h using 1
  field_simp [hx]
  ring

private lemma f4_deriv_deriv_eq (x : ℝ) (hx : x ≠ 0) :
    deriv (deriv f4) x = 4 / x ^ 3 := by
  have heq : (deriv f4) =ᶠ[𝓝 x] fun y : ℝ => 1 / 2 - 2 / y ^ 2 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact f4_deriv_eq y hy
  have hderiv2 : HasDerivAt (deriv f4) (4 / x ^ 3) x :=
    (f4_second_hasDerivAt x hx).congr_of_eventuallyEq heq
  exact hderiv2.deriv

private lemma f4_val_neg2 : f4 (-2) = -2 := by
  unfold f4
  norm_num

private lemma f4_val_two : f4 2 = 2 := by
  unfold f4
  norm_num

private lemma isLocalMax_neg2 : IsLocalMax f4 (-2) := by
  apply isLocalMax_of_deriv_deriv_neg
  · rw [f4_deriv_deriv_eq (-2) (by norm_num)]
    norm_num
  · rw [f4_deriv_eq (-2) (by norm_num)]
    norm_num
  · exact (f4_hasDerivAt (-2) (by norm_num)).continuousAt

private lemma isLocalMin_two : IsLocalMin f4 2 := by
  apply isLocalMin_of_deriv_deriv_pos
  · rw [f4_deriv_deriv_eq 2 (by norm_num)]
    norm_num
  · rw [f4_deriv_eq 2 (by norm_num)]
    norm_num
  · exact (f4_hasDerivAt 2 (by norm_num)).continuousAt

private lemma not_isLocalMax_two : ¬ IsLocalMax f4 2 := by
  intro h
  have hev : ∀ᶠ y in 𝓝 (2 : ℝ), f4 y ≤ f4 2 := by
    simpa [IsLocalMax, IsMaxFilter] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let y : ℝ := 2 + ε / 2
  have hy2 : (2 : ℝ) < y := by dsimp [y]; linarith
  have hypos : 0 < y := by linarith
  have hdist : dist y 2 < ε := by
    rw [Real.dist_eq]
    have hy : y - 2 = ε / 2 := by dsimp [y]; ring
    rw [hy, abs_of_pos (by linarith)]
    linarith
  have hle : f4 y ≤ f4 2 := hball hdist
  have hdiff : f4 y - f4 2 = (y - 2) ^ 2 / (2 * y) := by
    unfold f4
    field_simp [ne_of_gt hypos]
    norm_num
    ring
  have hpos : 0 < (y - 2) ^ 2 / (2 * y) := by
    have hnum : 0 < (y - 2) ^ 2 := by
      exact sq_pos_of_ne_zero (by linarith)
    have hden : 0 < 2 * y := by linarith
    exact div_pos hnum hden
  linarith

private lemma not_isLocalMin_neg2 : ¬ IsLocalMin f4 (-2) := by
  intro h
  have hev : ∀ᶠ y in 𝓝 (-2 : ℝ), f4 (-2) ≤ f4 y := by
    simpa [IsLocalMin, IsMinFilter] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (ε / 2) (1 / 2)
  have htpos : 0 < t := by
    apply lt_min
    · linarith
    · norm_num
  have ht_le_eps : t < ε := by
    have h1 : t ≤ ε / 2 := min_le_left _ _
    linarith
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let y : ℝ := -2 + t
  have hdist : dist y (-2) < ε := by
    rw [Real.dist_eq]
    have hy : y - (-2) = t := by dsimp [y]; ring
    rw [hy, abs_of_pos htpos]
    exact ht_le_eps
  have hle : f4 (-2) ≤ f4 y := hball hdist
  have hyneg : y < 0 := by dsimp [y]; linarith
  have hdiff : f4 y - f4 (-2) = (y + 2) ^ 2 / (2 * y) := by
    unfold f4
    field_simp [ne_of_lt hyneg]
    norm_num
    ring
  have hneg : (y + 2) ^ 2 / (2 * y) < 0 := by
    have hnum : 0 < (y + 2) ^ 2 := by
      exact sq_pos_of_ne_zero (by dsimp [y]; linarith)
    have hden : 2 * y < 0 := by linarith
    exact div_neg_of_pos_of_neg hnum hden
  linarith

private lemma localMax_unique {x : ℝ} (hx : x ≠ 0) (hmax : IsLocalMax f4 x) : x = -2 := by
  have hd : deriv f4 x = 0 := hmax.deriv_eq_zero
  rw [f4_deriv_eq x hx] at hd
  have hx2 : x ^ 2 = 4 := by
    field_simp [hx] at hd
    linarith
  have hfac : (x - 2) * (x + 2) = 0 := by
    ring_nf
    linarith
  rcases mul_eq_zero.mp hfac with h | h
  · exfalso
    apply not_isLocalMax_two
    have hxeq : x = 2 := by linarith
    rwa [hxeq] at hmax
  · linarith

private lemma localMin_unique {x : ℝ} (hx : x ≠ 0) (hmin : IsLocalMin f4 x) : x = 2 := by
  have hd : deriv f4 x = 0 := hmin.deriv_eq_zero
  rw [f4_deriv_eq x hx] at hd
  have hx2 : x ^ 2 = 4 := by
    field_simp [hx] at hd
    linarith
  have hfac : (x - 2) * (x + 2) = 0 := by
    ring_nf
    linarith
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    apply not_isLocalMin_neg2
    have hxeq : x = -2 := by linarith
    rwa [hxeq] at hmin

theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  refine ⟨f4_val_neg2, f4_val_two, isLocalMax_neg2, isLocalMin_two, ?_, ?_⟩
  · intro x hx hmax
    exact localMax_unique hx hmax
  · intro x hx hmin
    exact localMin_unique hx hmin

private lemma f4_continuousOn_Ioi : ContinuousOn f4 (Set.Ioi (0 : ℝ)) := by
  intro x hx
  exact (f4_hasDerivAt x (ne_of_gt hx)).continuousAt.continuousWithinAt

private lemma f4_continuousOn_Iio : ContinuousOn f4 (Set.Iio (0 : ℝ)) := by
  intro x hx
  exact (f4_hasDerivAt x (ne_of_lt hx)).continuousAt.continuousWithinAt

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  have hpos : ∀ x : ℝ, 0 < x → 0 < deriv (deriv f4) x := by
    intro x hx
    rw [f4_deriv_deriv_eq x (ne_of_gt hx)]
    exact div_pos (by norm_num) (pow_pos hx 3)
  have hneg : ∀ x : ℝ, x < 0 → deriv (deriv f4) x < 0 := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_lt hx
    rw [f4_deriv_deriv_eq x hxne]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    have hx3 : x ^ 3 < 0 := by
      have h : x ^ 3 = x * x ^ 2 := by ring
      rw [h]
      exact mul_neg_of_neg_of_pos hx hx2
    exact div_neg_of_pos_of_neg (by norm_num) hx3
  refine ⟨hpos, hneg, ?_, ?_⟩
  · apply strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ)) f4_continuousOn_Ioi
    intro x hx
    have hxpos : 0 < x := hx
    have hstep : deriv^[2] f4 x = deriv (deriv f4) x := rfl
    rw [hstep]
    exact hpos x hxpos
  · apply strictConcaveOn_of_deriv2_neg' (convex_Iio (0 : ℝ)) f4_continuousOn_Iio
    intro x hx
    have hxneg : x < 0 := hx
    have hstep : deriv^[2] f4 x = deriv (deriv f4) x := rfl
    rw [hstep]
    exact hneg x hxneg

private lemma f4_odd (x : ℝ) : f4 (-x) = -f4 x := by
  unfold f4
  rw [neg_sq, mul_neg, div_neg]

private lemma f4_strictMonoOn_Iic : StrictMonoOn f4 (Set.Iic (-2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic (-2 : ℝ))
  · exact f4_continuousOn_Iio.mono (fun x hx => lt_of_le_of_lt hx (by norm_num))
  · intro x hx
    rw [interior_Iic] at hx
    have hxlt : x < -2 := hx
    have hxne : x ≠ 0 := by linarith
    rw [f4_deriv_eq x hxne]
    have hx2 : 4 < x ^ 2 := by nlinarith
    have hx2pos : 0 < x ^ 2 := by positivity
    have hdiv : 2 / x ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ hx2pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

private lemma f4_strictMonoOn_Ici : StrictMonoOn f4 (Set.Ici (2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (2 : ℝ))
  · exact f4_continuousOn_Ioi.mono (fun x hx => lt_of_lt_of_le (by norm_num) hx)
  · intro x hx
    rw [interior_Ici] at hx
    have hxgt : 2 < x := hx
    have hxne : x ≠ 0 := by linarith
    rw [f4_deriv_eq x hxne]
    have hx2 : 4 < x ^ 2 := by nlinarith
    have hx2pos : 0 < x ^ 2 := by positivity
    have hdiv : 2 / x ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ hx2pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

private lemma f4_strictAntiOn_Ico : StrictAntiOn f4 (Set.Ico (-2 : ℝ) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico (-2 : ℝ) 0)
  · exact f4_continuousOn_Iio.mono (fun x hx => hx.2)
  · intro x hx
    rw [interior_Ico] at hx
    have hxne : x ≠ 0 := ne_of_lt hx.2
    rw [f4_deriv_eq x hxne]
    have hx2 : x ^ 2 < 4 := by nlinarith [hx.1, hx.2]
    have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    have hdiv : 1 / 2 < 2 / x ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hx2pos]
      linarith
    linarith

private lemma f4_strictAntiOn_Ioc : StrictAntiOn f4 (Set.Ioc (0 : ℝ) 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc (0 : ℝ) 2)
  · exact f4_continuousOn_Ioi.mono (fun x hx => hx.1)
  · intro x hx
    rw [interior_Ioc] at hx
    have hxne : x ≠ 0 := ne_of_gt hx.1
    rw [f4_deriv_eq x hxne]
    have hx2 : x ^ 2 < 4 := by nlinarith [hx.1, hx.2]
    have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    have hdiv : 1 / 2 < 2 / x ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hx2pos]
      linarith
    linarith

private lemma f4_tendsto_nhdsGT_zero : Tendsto f4 (𝓝[>] (0 : ℝ)) atTop := by
  have h2inv : Tendsto (fun x : ℝ => 2 * x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ h2inv
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpos : 0 < x := hx
  have hrew : f4 x = x / 2 + 2 * x⁻¹ := by
    unfold f4
    field_simp [hxpos.ne']
    ring
  rw [hrew]
  linarith

private lemma f4_tendsto_nhdsLT_zero : Tendsto f4 (𝓝[<] (0 : ℝ)) atBot := by
  have h2inv : Tendsto (fun x : ℝ => 2 * x⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    Filter.Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_inv_nhdsLT_zero
  refine tendsto_atBot_mono' (𝓝[<] (0 : ℝ)) ?_ h2inv
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxneg : x < 0 := hx
  have hrew : f4 x = x / 2 + 2 * x⁻¹ := by
    unfold f4
    field_simp [hxneg.ne]
    ring
  rw [hrew]
  linarith

private lemma f4_oblique_atTop :
    Tendsto (fun x : ℝ => f4 x - x / 2) atTop (𝓝 (0 : ℝ)) := by
  have h2inv : Tendsto (fun x : ℝ => 2 * x⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine h2inv.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
  unfold f4
  field_simp [hx]
  ring

private lemma f4_oblique_atBot :
    Tendsto (fun x : ℝ => f4 x - x / 2) atBot (𝓝 (0 : ℝ)) := by
  have h2inv : Tendsto (fun x : ℝ => 2 * x⁻¹) atBot (𝓝 (0 : ℝ)) := by
    simpa using tendsto_inv_atBot_zero.const_mul (2 : ℝ)
  refine h2inv.congr' ?_
  filter_upwards [Filter.eventually_ne_atBot (0 : ℝ)] with x hx
  unfold f4
  field_simp [hx]
  ring

theorem p4_3 : p4_3_stmt :=
  ⟨f4_odd, f4_strictMonoOn_Iic, f4_strictMonoOn_Ici, f4_strictAntiOn_Ico,
    f4_strictAntiOn_Ioc, f4_tendsto_nhdsGT_zero, f4_tendsto_nhdsLT_zero,
    f4_oblique_atTop, f4_oblique_atBot⟩

theorem p4 : p4_stmt := by
  unfold p4_stmt
  exact ⟨p4_1, p4_2, p4_3⟩

end

end awesome_exams.ma117.final.y2023_fall.p4
