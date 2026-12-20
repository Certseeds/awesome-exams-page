module

public import awesome_exams.ma117.final.y2020_fall.p1_3.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p1_3

open Filter
open scoped Topology

public section

private noncomputable def g1 (x : ℝ) : ℝ :=
  if x = 0 then 0
  else 4 * x ^ 3 * Real.sin (x⁻¹) - x ^ 2 * Real.cos (x⁻¹)

private noncomputable def g2 (x : ℝ) : ℝ :=
  if x = 0 then 0
  else (12 * x ^ 2 - 1) * Real.sin (x⁻¹) - 6 * x * Real.cos (x⁻¹)

private lemma f1_3_zero : f1_3 0 = 0 := by
  unfold f1_3
  simp

private lemma f1_3_of_ne {t : ℝ} (ht : t ≠ 0) : f1_3 t = t ^ 4 * Real.sin (1 / t) := by
  unfold f1_3
  simp [ht]

private lemma g1_zero : g1 0 = 0 := by
  unfold g1
  simp

private lemma g1_of_ne {t : ℝ} (ht : t ≠ 0) :
    g1 t = 4 * t ^ 3 * Real.sin (t⁻¹) - t ^ 2 * Real.cos (t⁻¹) := by
  unfold g1
  simp [ht]

private lemma g2_zero : g2 0 = 0 := by
  unfold g2
  simp

private lemma g2_of_ne {t : ℝ} (ht : t ≠ 0) :
    g2 t = (12 * t ^ 2 - 1) * Real.sin (t⁻¹) - 6 * t * Real.cos (t⁻¹) := by
  unfold g2
  simp [ht]

private lemma hasDerivAt_sin_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.sin (y⁻¹)) (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹)) x := by
  have hrec : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hsin : HasDerivAt Real.sin (Real.cos (x⁻¹)) (x⁻¹) := Real.hasDerivAt_sin (x⁻¹)
  exact hsin.comp x hrec

private lemma hasDerivAt_cos_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.cos (y⁻¹)) ((-Real.sin (x⁻¹)) * (-(x ^ 2)⁻¹)) x := by
  have hrec : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hcos : HasDerivAt Real.cos (-Real.sin (x⁻¹)) (x⁻¹) := Real.hasDerivAt_cos (x⁻¹)
  exact hcos.comp x hrec

private lemma hasDerivAt_f_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt f1_3 (g1 x) x := by
  have hpow4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hprod : HasDerivAt (fun y : ℝ => y ^ 4 * Real.sin (y⁻¹))
      (4 * x ^ 3 * Real.sin (x⁻¹) + x ^ 4 * (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹))) x := by
    simpa using hpow4.fun_mul (hasDerivAt_sin_inv hx)
  have hprod' : HasDerivAt (fun y : ℝ => y ^ 4 * Real.sin (y⁻¹)) (g1 x) x := by
    refine hprod.congr_deriv ?_
    rw [g1_of_ne hx]
    field_simp [hx]
    ring
  have hloc : f1_3 =ᶠ[𝓝 x] fun y : ℝ => y ^ 4 * Real.sin (y⁻¹) := by
    filter_upwards [eventually_ne_nhds (a := x) (b := (0 : ℝ)) hx] with y hy
    unfold f1_3
    simp [hy, one_div]
  exact hprod'.congr_of_eventuallyEq hloc

private lemma hasDerivAt_f_zero : HasDerivAt f1_3 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hg : Tendsto (fun t : ℝ => t ^ 3 * Real.sin (t⁻¹))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcube : Tendsto (fun t : ℝ => ‖t‖ ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => ‖t‖ ^ 3) := by fun_prop
      have h : Tendsto (fun t : ℝ => ‖t‖ ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h' := (hcont.continuousAt (x := (0 : ℝ))).tendsto
        simpa using h'
      exact h.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine squeeze_zero' (f := fun t : ℝ => ‖t ^ 3 * Real.sin (t⁻¹)‖)
      (g := fun t : ℝ => ‖t‖ ^ 3) ?_ ?_ hcube
    · exact Eventually.of_forall fun t => norm_nonneg _
    · filter_upwards with t
      have hsin : ‖Real.sin (t⁻¹)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      calc ‖t ^ 3 * Real.sin (t⁻¹)‖ = ‖t ^ 3‖ * ‖Real.sin (t⁻¹)‖ := norm_mul _ _
        _ = ‖t‖ ^ 3 * ‖Real.sin (t⁻¹)‖ := by rw [norm_pow]
        _ ≤ ‖t‖ ^ 3 * 1 := by gcongr
        _ = ‖t‖ ^ 3 := mul_one _
  have heq : (fun t : ℝ => t ^ 3 * Real.sin (t⁻¹)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => t⁻¹ • (f1_3 (0 + t) - f1_3 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, f1_3_zero, f1_3_of_ne ht0]
    simp only [one_div, smul_eq_mul]
    field_simp [ht0]
    ring
  exact Tendsto.congr' heq hg

private lemma deriv_f_eq_g1 : deriv f1_3 = g1 := by
  funext x
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_f_zero.deriv, g1_zero]
  · exact (hasDerivAt_f_ne hx).deriv

private lemma hasDerivAt_g1_zero : HasDerivAt g1 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbase : Tendsto (fun t : ℝ => 4 * t ^ 2 * Real.sin (t⁻¹) - t * Real.cos (t⁻¹))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm1 : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => ‖t‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h' := (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto
        simpa using h'
      exact h.mono_left nhdsWithin_le_nhds
    have hpow2 : Tendsto (fun t : ℝ => ‖t‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hnorm1.mul hnorm1
      simpa [sq] using h
    have hboundfun : Tendsto (fun t : ℝ => 4 * ‖t‖ ^ 2 + ‖t‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (4 : ℝ))).mul hpow2
      have h2 := h.add hnorm1
      simpa using h2
    apply squeeze_zero'
    · exact Eventually.of_forall fun t => norm_nonneg _
    · filter_upwards with t
      have hsin : ‖Real.sin (t⁻¹)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      have hcos : ‖Real.cos (t⁻¹)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      have hA : ‖4 * t ^ 2 * Real.sin (t⁻¹)‖ ≤ 4 * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow]
        have h4 : ‖(4 : ℝ)‖ = 4 := by simp
        calc ‖(4 : ℝ)‖ * ‖t‖ ^ 2 * ‖Real.sin (t⁻¹)‖
            ≤ 4 * ‖t‖ ^ 2 * 1 := by
              rw [h4]
              gcongr
          _ = 4 * ‖t‖ ^ 2 := by ring
      have hB : ‖t * Real.cos (t⁻¹)‖ ≤ ‖t‖ := by
        rw [norm_mul]
        calc ‖t‖ * ‖Real.cos (t⁻¹)‖ ≤ ‖t‖ * 1 := by gcongr
          _ = ‖t‖ := mul_one _
      calc ‖4 * t ^ 2 * Real.sin (t⁻¹) - t * Real.cos (t⁻¹)‖
          ≤ ‖4 * t ^ 2 * Real.sin (t⁻¹)‖ + ‖t * Real.cos (t⁻¹)‖ := norm_sub_le _ _
        _ ≤ 4 * ‖t‖ ^ 2 + ‖t‖ := add_le_add hA hB
    · exact hboundfun
  have heq : (fun t : ℝ => 4 * t ^ 2 * Real.sin (t⁻¹) - t * Real.cos (t⁻¹))
      =ᶠ[𝓝[≠] (0 : ℝ)] (fun t : ℝ => t⁻¹ • (g1 (0 + t) - g1 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, g1_zero, g1_of_ne ht0]
    simp only [smul_eq_mul]
    field_simp [ht0]
    ring
  exact Tendsto.congr' heq hbase

private lemma hasDerivAt_g1_ne {x : ℝ} (hx : x ≠ 0) : HasDerivAt g1 (g2 x) x := by
  have hpow3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hpow2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hA0 : HasDerivAt (fun y : ℝ => 4 * y ^ 3) (4 * (3 * x ^ 2)) x := by
    simpa using hpow3.const_mul 4
  have hA : HasDerivAt (fun y : ℝ => 4 * y ^ 3 * Real.sin (y⁻¹))
      (4 * (3 * x ^ 2) * Real.sin (x⁻¹) +
        4 * x ^ 3 * (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹))) x := by
    simpa using hA0.fun_mul (hasDerivAt_sin_inv hx)
  have hB : HasDerivAt (fun y : ℝ => y ^ 2 * Real.cos (y⁻¹))
      (2 * x * Real.cos (x⁻¹) +
        x ^ 2 * ((-Real.sin (x⁻¹)) * (-(x ^ 2)⁻¹))) x := by
    simpa using hpow2.fun_mul (hasDerivAt_cos_inv hx)
  have hfun : HasDerivAt (fun y : ℝ => 4 * y ^ 3 * Real.sin (y⁻¹) -
      y ^ 2 * Real.cos (y⁻¹)) (g2 x) x := by
    have h := hA.fun_sub hB
    refine h.congr_deriv ?_
    rw [g2_of_ne hx]
    field_simp [hx]
    ring
  have hloc : g1 =ᶠ[𝓝 x] fun y : ℝ => 4 * y ^ 3 * Real.sin (y⁻¹) -
      y ^ 2 * Real.cos (y⁻¹) := by
    filter_upwards [eventually_ne_nhds (a := x) (b := (0 : ℝ)) hx] with y hy
    exact g1_of_ne hy
  exact hfun.congr_of_eventuallyEq hloc

private lemma deriv_g1_eq_g2 : deriv g1 = g2 := by
  funext x
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_g1_zero.deriv, g2_zero]
  · exact (hasDerivAt_g1_ne hx).deriv

private lemma not_differentiableAt_g2_zero : ¬ DifferentiableAt ℝ g2 0 := by
  intro hdiff
  have hcont : ContinuousAt g2 0 := hdiff.continuousAt
  let hseq : ℕ → ℝ := fun n => 1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
  have hden_ne : ∀ n : ℕ, Real.pi / 2 + (n : ℝ) * (2 * Real.pi) ≠ 0 := by
    intro n
    have hprod : 0 ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_nonneg (Nat.cast_nonneg n) (by linarith [Real.pi_pos])
    have hhalf : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    linarith
  have hden_tend : Tendsto (fun n : ℕ => Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
      atTop atTop := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      hcast.atTop_mul_const (by linarith [Real.pi_pos])
    have h := tendsto_atTop_add_const_right atTop (Real.pi / 2) hmul
    convert h using 1
    ext n
    ring
  have hseq_tend : Tendsto hseq atTop (𝓝 0) := by
    have h := hden_tend.inv_tendsto_atTop
    rw [Pi.inv_def] at h
    simpa [hseq, one_div] using h
  have h1 : ∀ n : ℕ, 1 / hseq n = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    intro n
    have hd := hden_ne n
    dsimp [hseq]
    field_simp [hd]
  have hseq_ne : ∀ n : ℕ, hseq n ≠ 0 := by
    intro n
    dsimp [hseq]
    exact div_ne_zero one_ne_zero (hden_ne n)
  have hg2val : ∀ n : ℕ, g2 (hseq n) = 12 * (hseq n) ^ 2 - 1 := by
    intro n
    have hxne := hseq_ne n
    have hsin : Real.sin ((hseq n)⁻¹) = 1 := by
      rw [← one_div, h1 n, Real.sin_add_nat_mul_two_pi (Real.pi / 2) n,
        Real.sin_pi_div_two]
    have hcos : Real.cos ((hseq n)⁻¹) = 0 := by
      rw [← one_div, h1 n, Real.cos_add_nat_mul_two_pi (Real.pi / 2) n,
        Real.cos_pi_div_two]
    rw [g2_of_ne hxne, hsin, hcos]
    ring
  have hpoly_tend : Tendsto (fun n : ℕ => 12 * (hseq n) ^ 2 - 1) atTop (𝓝 (-1)) := by
    have hsq : Tendsto (fun n : ℕ => (hseq n) ^ 2) atTop (𝓝 0) := by
      have h := hseq_tend.mul hseq_tend
      simpa [sq] using h
    have h12 : Tendsto (fun n : ℕ => 12 * (hseq n) ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (12 : ℝ))).mul hsq
      simpa using h
    have hsub : Tendsto (fun n : ℕ => 12 * (hseq n) ^ 2 - 1) atTop (𝓝 (-1)) := by
      have h := h12.sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h
    exact hsub
  have hcomp_neg : Tendsto (fun n : ℕ => g2 (hseq n)) atTop (𝓝 (-1)) := by
    have heq : (fun n : ℕ => 12 * (hseq n) ^ 2 - 1) =ᶠ[atTop]
        (fun n : ℕ => g2 (hseq n)) :=
      Eventually.of_forall fun n => (hg2val n).symm
    exact Tendsto.congr' heq hpoly_tend
  have hcomp_zero : Tendsto (fun n : ℕ => g2 (hseq n)) atTop (𝓝 (g2 0)) := by
    have h := hcont.tendsto.comp hseq_tend
    simpa [Function.comp_def] using h
  have huniq : (-1 : ℝ) = g2 0 := tendsto_nhds_unique hcomp_neg hcomp_zero
  rw [g2_zero] at huniq
  norm_num at huniq

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_f_zero.differentiableAt
  · exact hasDerivAt_f_zero.deriv
  · rw [deriv_f_eq_g1]
    exact hasDerivAt_g1_zero.differentiableAt
  · rw [deriv_f_eq_g1]
    exact hasDerivAt_g1_zero.deriv
  · rw [deriv_f_eq_g1, deriv_g1_eq_g2]
    exact not_differentiableAt_g2_zero

end

end awesome_exams.ma117.final.y2020_fall.p1_3
