module

public import awesome_exams.ma127.final.y2022_spring.p2_3.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p2_3

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma deriv_exp_neg_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * Real.exp (-(s ^ 2)))
      (r * Real.exp (-(r ^ 2))) r := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hneg : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * r)) r := hsq.neg
  have hcomp0 := (Real.hasDerivAt_exp (-(r ^ 2))).comp r hneg
  have hcomp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2)))
      (Real.exp (-(r ^ 2)) * -(2 * r)) r := by
    simpa [Function.comp_def] using hcomp0
  have hmul := hcomp.const_mul (-(1 / 2 : ℝ))
  convert hmul using 1
  ring

private lemma exp_disk_integral :
    (∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1},
      Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) =
      Real.pi * (1 - Real.exp (-1)) := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  let g : ℝ × ℝ → ℝ := fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))
  have hSmeas : MeasurableSet S := by
    have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  have hstep1 : (∫ q in S, g q) = ∫ q : ℝ × ℝ, S.indicator g q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, g q) = Real.pi * (1 - Real.exp (-1))
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator g q) =
      ∫ p in polarCoord.target, p.1 • S.indicator g (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator g)).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator g (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ 1 then p.1 * Real.exp (-(p.1 ^ 2)) else 0) * 1)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator g (polarCoord.symm p) =
      (if p.1 ≤ 1 then p.1 * Real.exp (-(p.1 ^ 2)) else 0) * 1
    rw [polarCoord_target] at hp
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ 1 := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h
        nlinarith [sq_nonneg (p.1 - 1), hp.1, h]
      · intro h
        nlinarith [mul_le_mul_of_nonneg_left h hp.1.le]
    have hgval : g (polarCoord.symm p) = Real.exp (-(p.1 ^ 2)) := by
      dsimp [g]
      rw [hnorm]
    by_cases hle : p.1 ≤ 1
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem, hgval]
      simp [hle]
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then p.1 * Real.exp (-(p.1 ^ 2)) else 0) * 1) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r * Real.exp (-(r ^ 2)) else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ 1 then r * Real.exp (-(r ^ 2)) else 0))
      (fun _ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r * Real.exp (-(r ^ 2)) else 0)) =
      (1 / 2 : ℝ) * (1 - Real.exp (-1)) := by
    have hind : (fun r : ℝ => if r ≤ 1 then r * Real.exp (-(r ^ 2)) else 0) =
        (Iic 1).indicator (fun r : ℝ => r * Real.exp (-(r ^ 2))) := by
      funext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc (0 : ℝ) 1 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * Real.exp (-(s ^ 2)))
          (x * Real.exp (-(x ^ 2))) x := fun x _ => deriv_exp_neg_sq x
    have hint : IntervalIntegrable (fun x : ℝ => x * Real.exp (-(x ^ 2)))
        volume (0 : ℝ) 1 := by
      have hcont : Continuous fun x : ℝ => x * Real.exp (-(x ^ 2)) := by fun_prop
      exact hcont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
    ring
  have htheta_int : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    rw [max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [hr_int, htheta_int]
  ring

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt integral23 disk23
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} =
      {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ 1} := by
    ext p
    simp [MeasurableEquiv.finTwoArrow_apply]
  rw [← hpre]
  have hfun : (fun p : Fin 2 → ℝ => Real.exp (-(p 0 ^ 2 + p 1 ^ 2))) =
      fun p : Fin 2 → ℝ => Real.exp (-((MeasurableEquiv.finTwoArrow (α := ℝ) p).1 ^ 2 +
        (MeasurableEquiv.finTwoArrow (α := ℝ) p).2 ^ 2)) := by
    funext p
    simp [MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  exact ((volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
    (fun q : ℝ × ℝ => Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))
    {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1}).trans exp_disk_integral

end

end awesome_exams.ma127.final.y2022_spring.p2_3
