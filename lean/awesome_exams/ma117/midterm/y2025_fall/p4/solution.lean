module

public import awesome_exams.ma117.midterm.y2025_fall.p4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p4

public section

private lemma hasDerivAt_f4_zero : HasDerivAt f4 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun t : ℝ => t * |t ^ 3 - t|) 0 := by
    fun_prop
  have ht : Tendsto (fun t : ℝ => t * |t ^ 3 - t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hcont.tendsto.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa using h
  have heq : (fun t : ℝ => t⁻¹ • (f4 (0 + t) - f4 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => t * |t ^ 3 - t| := by
    filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with t ht0
    have ht0' : t ≠ 0 := by simpa using ht0
    have hf40 : f4 0 = 0 := by norm_num [f4]
    rw [hf40, sub_zero, zero_add]
    unfold f4
    simp only [smul_eq_mul]
    field_simp [ht0']
  exact ht.congr' heq.symm

private lemma not_differentiableAt_f4_one : ¬ DifferentiableAt ℝ f4 1 := by
  have hf41 : f4 1 = 0 := by norm_num [f4]
  have hxgt : ∀ᶠ x in 𝓝[>] (1 : ℝ), (1 : ℝ) < x := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ))] with x hx
    exact hx
  have hR_eq : slope f4 1 =ᶠ[𝓝[>] (1 : ℝ)] fun x : ℝ => x ^ 3 * (x + 1) := by
    filter_upwards [hxgt] with x hx
    have hx1 : (1 : ℝ) < x := hx
    rw [slope_def_field, hf41, sub_zero]
    unfold f4
    have hpos : 0 < x ^ 3 - x := by
      have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
      rw [hfac]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [abs_of_pos hpos]
    field_simp [show x - 1 ≠ 0 by linarith]
    ring
  have hR : Tendsto (slope f4 1) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ 3 * (x + 1)) 1 := by fun_prop
    have htend : Tendsto (fun x : ℝ => x ^ 3 * (x + 1)) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
      have h := hcont.tendsto.mono_left
        (show 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
      convert h using 1
      norm_num
    exact htend.congr' hR_eq.symm
  have hxlt : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))] with x hx
    exact hx
  have hxgt0 : ∀ᶠ x in 𝓝[<] (1 : ℝ), (0 : ℝ) < x :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hL_eq : slope f4 1 =ᶠ[𝓝[<] (1 : ℝ)] fun x : ℝ => -(x ^ 3 * (x + 1)) := by
    filter_upwards [hxlt, hxgt0] with x hx1 hx0
    have hx1' : x < 1 := hx1
    have hx0' : (0 : ℝ) < x := hx0
    rw [slope_def_field, hf41, sub_zero]
    unfold f4
    have hneg : x ^ 3 - x < 0 := by
      have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
      rw [hfac]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hx0' (by linarith)) (by linarith)
    rw [abs_of_neg hneg]
    field_simp [show x - 1 ≠ 0 by linarith]
    ring
  have hL : Tendsto (slope f4 1) (𝓝[<] (1 : ℝ)) (𝓝 (-2)) := by
    have hcont : ContinuousAt (fun x : ℝ => -(x ^ 3 * (x + 1))) 1 := by fun_prop
    have htend : Tendsto (fun x : ℝ => -(x ^ 3 * (x + 1))) (𝓝[<] (1 : ℝ)) (𝓝 (-2)) := by
      have h := hcont.tendsto.mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
      convert h using 1
      norm_num
    exact htend.congr' hL_eq.symm
  intro hdiff
  have hslope := hdiff.hasDerivAt.tendsto_slope
  have hR' := hslope.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))
  have hL' := hslope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  have h1 : deriv f4 1 = 2 := tendsto_nhds_unique hR' hR
  have h2 : deriv f4 1 = -2 := tendsto_nhds_unique hL' hL
  linarith

private lemma not_differentiableAt_f4_neg_one : ¬ DifferentiableAt ℝ f4 (-1) := by
  have hf4m1 : f4 (-1) = 0 := by norm_num [f4]
  have hxgt : ∀ᶠ x in 𝓝[>] (-1 : ℝ), (-1 : ℝ) < x := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (-1 : ℝ))] with x hx
    exact hx
  have hxlt0 : ∀ᶠ x in 𝓝[>] (-1 : ℝ), x < 0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hR_eq : slope f4 (-1) =ᶠ[𝓝[>] (-1 : ℝ)] fun x : ℝ => x ^ 3 * (x - 1) := by
    filter_upwards [hxgt, hxlt0] with x hx0 hx1
    have hxgt' : (-1 : ℝ) < x := hx0
    have hxlt' : x < 0 := hx1
    rw [slope_def_field, hf4m1, sub_zero, show x - (-1 : ℝ) = x + 1 by ring]
    unfold f4
    have hpos : 0 < x ^ 3 - x := by
      have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
      rw [hfac]
      exact mul_pos
        (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    rw [abs_of_pos hpos]
    field_simp [show x + 1 ≠ 0 by linarith]
    ring
  have hR : Tendsto (slope f4 (-1)) (𝓝[>] (-1 : ℝ)) (𝓝 2) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ 3 * (x - 1)) (-1) := by fun_prop
    have htend : Tendsto (fun x : ℝ => x ^ 3 * (x - 1)) (𝓝[>] (-1 : ℝ)) (𝓝 2) := by
      have h := hcont.tendsto.mono_left
        (show 𝓝[>] (-1 : ℝ) ≤ 𝓝 (-1 : ℝ) from nhdsWithin_le_nhds)
      convert h using 1
      norm_num
    exact htend.congr' hR_eq.symm
  have hxlt : ∀ᶠ x in 𝓝[<] (-1 : ℝ), x < -1 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (-1 : ℝ))] with x hx
    exact hx
  have hL_eq : slope f4 (-1) =ᶠ[𝓝[<] (-1 : ℝ)] fun x : ℝ => -(x ^ 3 * (x - 1)) := by
    filter_upwards [hxlt] with x hx
    have hxlt' : x < -1 := hx
    rw [slope_def_field, hf4m1, sub_zero, show x - (-1 : ℝ) = x + 1 by ring]
    unfold f4
    have hneg : x ^ 3 - x < 0 := by
      have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    rw [abs_of_neg hneg]
    field_simp [show x + 1 ≠ 0 by linarith]
    ring
  have hL : Tendsto (slope f4 (-1)) (𝓝[<] (-1 : ℝ)) (𝓝 (-2)) := by
    have hcont : ContinuousAt (fun x : ℝ => -(x ^ 3 * (x - 1))) (-1) := by fun_prop
    have htend : Tendsto (fun x : ℝ => -(x ^ 3 * (x - 1))) (𝓝[<] (-1 : ℝ)) (𝓝 (-2)) := by
      have h := hcont.tendsto.mono_left
        (show 𝓝[<] (-1 : ℝ) ≤ 𝓝 (-1 : ℝ) from nhdsWithin_le_nhds)
      convert h using 1
      norm_num
    exact htend.congr' hL_eq.symm
  intro hdiff
  have hslope := hdiff.hasDerivAt.tendsto_slope
  have hR' := hslope.mono_left (nhdsGT_le_nhdsNE (-1 : ℝ))
  have hL' := hslope.mono_left (nhdsLT_le_nhdsNE (-1 : ℝ))
  have h1 : deriv f4 (-1) = 2 := tendsto_nhds_unique hR' hR
  have h2 : deriv f4 (-1) = -2 := tendsto_nhds_unique hL' hL
  linarith

private lemma differentiableAt_f4_of_ne_zero_one_neg_one
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    DifferentiableAt ℝ f4 x := by
  have hg_diff : DifferentiableAt ℝ (fun y : ℝ => y ^ 3 - y) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hsub := hpow.sub (hasDerivAt_id x)
    have hfun : ((fun y : ℝ => y ^ 3) - id) = fun y : ℝ => y ^ 3 - y := by
      funext y
      simp [Pi.sub_apply]
    rw [hfun] at hsub
    exact hsub.differentiableAt
  have hgx_ne : x ^ 3 - x ≠ 0 := by
    have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
    rw [hfac]
    refine mul_ne_zero (mul_ne_zero hx0 ?_) ?_
    · intro h
      apply hx1
      linarith
    · intro h
      apply hxm1
      linarith
  have hgxe : (fun y : ℝ => y ^ 3 - y) x ≠ 0 := by simpa using hgx_ne
  have habs : DifferentiableAt ℝ (fun y : ℝ => |y ^ 3 - y|) x := by
    simpa using hg_diff.abs hgxe
  have hx2 : DifferentiableAt ℝ (fun y : ℝ => y ^ 2) x := differentiableAt_pow 2
  have hmul := hx2.mul habs
  have hfun : ((fun y : ℝ => y ^ 2) * (fun y : ℝ => |y ^ 3 - y|)) = f4 := by
    funext y
    simp [Pi.mul_apply, f4]
  rw [hfun] at hmul
  exact hmul

theorem p4 : p4_stmt := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hnot
    by_contra h
    push Not at h
    obtain ⟨hxm1, hx1⟩ := h
    apply hnot
    by_cases hx0 : x = 0
    · subst x
      exact hasDerivAt_f4_zero.differentiableAt
    · exact differentiableAt_f4_of_ne_zero_one_neg_one hx0 hx1 hxm1
  · rintro (rfl | rfl)
    · exact not_differentiableAt_f4_neg_one
    · exact not_differentiableAt_f4_one

end

end awesome_exams.ma117.midterm.y2025_fall.p4
