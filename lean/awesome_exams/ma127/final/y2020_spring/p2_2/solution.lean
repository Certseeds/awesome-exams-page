module

public import awesome_exams.ma127.final.y2020_spring.p2_2.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p2_2

open Filter
open scoped Topology

public section

private lemma not_differentiableAt_step :
    ¬ DifferentiableAt ℝ (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (0 : ℝ) := by
  intro hd
  have hcont : Tendsto (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (𝓝 (0 : ℝ))
      (𝓝 ((fun x : ℝ => if x = 0 then (0 : ℝ) else 1) 0)) := hd.continuousAt
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h
  have hcomp : Tendsto (fun n : ℕ => (fun x : ℝ => if x = 0 then (0 : ℝ) else 1)
        ((1 : ℝ) / ((n : ℝ) + 1))) atTop
      (𝓝 ((fun x : ℝ => if x = 0 then (0 : ℝ) else 1) 0)) := by
    simpa [Function.comp_def] using hcont.comp hseq
  have heq : (fun n : ℕ => (fun x : ℝ => if x = 0 then (0 : ℝ) else 1)
        ((1 : ℝ) / ((n : ℝ) + 1))) = fun _ => (1 : ℝ) := by
    funext n
    have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only
    split_ifs with h
    · exact absurd h hpos
    · rfl
  have hlim1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
      (𝓝 ((fun x : ℝ => if x = 0 then (0 : ℝ) else 1) 0)) :=
    hcomp.congr' (Eventually.of_forall fun n => congrFun heq n)
  have hlim2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have huniq := tendsto_nhds_unique hlim1 hlim2
  simp at huniq

private lemma optionA_axis_x : (fun x : ℝ => optionA2_2 x 0) = fun _ => (0 : ℝ) := by
  funext x
  simp [optionA2_2]

private lemma optionA_axis_y : (fun y : ℝ => optionA2_2 0 y) = fun _ => (0 : ℝ) := by
  funext y
  simp [optionA2_2]

private lemma optionB_axis_x : (fun x : ℝ => optionB2_2 x 0) =
    fun x : ℝ => if x = 0 then 0 else 1 := by
  funext x
  by_cases hx : x = 0
  · simp [optionB2_2, hx]
  · simp [optionB2_2, hx]

private lemma optionD_axis_y : (fun y : ℝ => optionD2_2 0 y) =
    fun y : ℝ => if y = 0 then 0 else 1 := by
  funext y
  by_cases hy : y = 0
  · simp [optionD2_2, hy]
  · simp [optionD2_2, hy]

private lemma optionC_axis_x (x : ℝ) :
    optionC2_2 x 0 = if x = 0 then 0 else |x| * Real.sin (1 / x ^ 2) := by
  by_cases hx : x = 0
  · simp [optionC2_2, hx]
  · simp [optionC2_2, hx, Real.sqrt_sq_eq_abs]

private noncomputable def seqC (phase : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (phase + (n : ℝ) * (2 * Real.pi)))⁻¹

private lemma seqC_arg_pos (phase : ℝ) (hphase : 0 < phase) (n : ℕ) :
    0 < phase + (n : ℝ) * (2 * Real.pi) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  nlinarith [hphase, mul_nonneg hn hp.le]

private lemma seqC_pos (phase : ℝ) (hphase : 0 < phase) (n : ℕ) : 0 < seqC phase n := by
  unfold seqC
  exact inv_pos.mpr (Real.sqrt_pos.mpr (seqC_arg_pos phase hphase n))

private lemma seqC_sq_inv (phase : ℝ) (hphase : 0 < phase) (n : ℕ) :
    1 / (seqC phase n) ^ 2 = phase + (n : ℝ) * (2 * Real.pi) := by
  have harg := seqC_arg_pos phase hphase n
  unfold seqC
  rw [inv_pow, one_div, inv_inv, Real.sq_sqrt harg.le]

private lemma tendsto_seqC_zero (phase : ℝ) (_hphase : 0 < phase) :
    Tendsto (seqC phase) atTop (𝓝 (0 : ℝ)) := by
  have hlin : Tendsto (fun n : ℕ => phase + (n : ℝ) * (2 * Real.pi)) atTop atTop := by
    have hc : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc
    have hadd : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + phase) atTop atTop :=
      tendsto_atTop_add_const_right atTop phase hmul
    convert hadd using 1
    funext n
    ring
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (phase + (n : ℝ) * (2 * Real.pi)))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  unfold seqC
  simpa [Function.comp_def] using hinv

private lemma tendsto_seqC_nhdsGT_zero (phase : ℝ) (hphase : 0 < phase) :
    Tendsto (seqC phase) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact tendsto_seqC_zero phase hphase
  · exact Eventually.of_forall fun n => seqC_pos phase hphase n

private lemma optionC_axis_slope_eq (phase : ℝ) (hphase : 0 < phase) (n : ℕ) :
    (seqC phase n)⁻¹ • ((fun x : ℝ => optionC2_2 x 0) (0 + seqC phase n) -
        (fun x : ℝ => optionC2_2 x 0) 0) = Real.sin phase := by
  let s := seqC phase n
  have hs : 0 < s := seqC_pos phase hphase n
  have hsne : s ≠ 0 := hs.ne'
  have hg : optionC2_2 s 0 = s * Real.sin (phase + (n : ℝ) * (2 * Real.pi)) := by
    rw [optionC_axis_x]
    split_ifs with h
    · exact absurd h hsne
    · rw [abs_of_pos hs, seqC_sq_inv phase hphase n]
  have hg0 : optionC2_2 0 0 = 0 := by
    simp [optionC2_2]
  have hper : Real.sin (phase + (n : ℝ) * (2 * Real.pi)) = Real.sin phase := by
    simp
  calc
    s⁻¹ • (optionC2_2 (0 + s) 0 - optionC2_2 0 0)
        = s⁻¹ * (s * Real.sin phase) := by
          rw [zero_add, hg0, sub_zero, hg, hper]
          rfl
    _ = (s⁻¹ * s) * Real.sin phase := by ring
    _ = Real.sin phase := by rw [inv_mul_cancel₀ hsne, one_mul]

private lemma not_differentiableAt_optionC_axis :
    ¬ DifferentiableAt ℝ (fun x : ℝ => optionC2_2 x 0) 0 := by
  intro hd
  let g : ℝ → ℝ := fun x => optionC2_2 x 0
  have hderiv : HasDerivAt g (deriv g 0) 0 := hd.hasDerivAt
  have hright := hderiv.tendsto_slope_zero_right
  have hphase1 : 0 < Real.pi / 2 := by positivity
  have hphase2 : 0 < 3 * Real.pi / 2 := by positivity
  have hsin1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hsin2 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcomp1 := hright.comp (tendsto_seqC_nhdsGT_zero (Real.pi / 2) hphase1)
  have hcomp2 := hright.comp (tendsto_seqC_nhdsGT_zero (3 * Real.pi / 2) hphase2)
  have heq1 : (fun n : ℕ => (seqC (Real.pi / 2) n)⁻¹ •
        (g (0 + seqC (Real.pi / 2) n) - g 0)) = fun _ => (1 : ℝ) := by
    funext n
    have h := optionC_axis_slope_eq (Real.pi / 2) hphase1 n
    rw [hsin1] at h
    simpa [g] using h
  have heq2 : (fun n : ℕ => (seqC (3 * Real.pi / 2) n)⁻¹ •
        (g (0 + seqC (3 * Real.pi / 2) n) - g 0)) = fun _ => (-1 : ℝ) := by
    funext n
    have h := optionC_axis_slope_eq (3 * Real.pi / 2) hphase2 n
    rw [hsin2] at h
    simpa [g] using h
  have hlim1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (deriv g 0)) := by
    exact hcomp1.congr' (Eventually.of_forall fun n => congrFun heq1 n)
  have hlim2 : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (deriv g 0)) := by
    exact hcomp2.congr' (Eventually.of_forall fun n => congrFun heq2 n)
  have h1eq : (1 : ℝ) = deriv g 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1
  have h2eq : (-1 : ℝ) = deriv g 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) hlim2
  have hcontra : (1 : ℝ) = -1 := h1eq.trans h2eq.symm
  norm_num at hcontra

theorem p2_2 : p2_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HasBothPartialDerivsAtOrigin2_2
    constructor
    · rw [optionA_axis_x]
      exact differentiableAt_const 0
    · rw [optionA_axis_y]
      exact differentiableAt_const 0
  · intro h
    unfold HasBothPartialDerivsAtOrigin2_2 at h
    rw [optionB_axis_x] at h
    exact not_differentiableAt_step h.1
  · intro h
    unfold HasBothPartialDerivsAtOrigin2_2 at h
    exact not_differentiableAt_optionC_axis h.1
  · intro h
    unfold HasBothPartialDerivsAtOrigin2_2 at h
    rw [optionD_axis_y] at h
    exact not_differentiableAt_step h.2

end

end awesome_exams.ma127.final.y2020_spring.p2_2
