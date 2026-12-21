module

public import awesome_exams.ma127.final.y2019_spring.p12.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p12

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private lemma partialFirst_cone (r θ : ℝ) :
    partialFirst12 conePatch12 r θ = ![Real.cos θ, Real.sin θ, 1] := by
  funext i
  fin_cases i <;> simp [partialFirst12, conePatch12]

private lemma partialSecond_cone (r θ : ℝ) :
    partialSecond12 conePatch12 r θ =
      ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> simp [partialSecond12, conePatch12]

private lemma partialFirst_cylinder (θ z : ℝ) :
    partialFirst12 cylinderPatch12 θ z = ![-Real.sin θ, Real.cos θ, 0] := by
  funext i
  fin_cases i <;> simp [partialFirst12, cylinderPatch12]

private lemma partialSecond_cylinder (θ z : ℝ) :
    partialSecond12 cylinderPatch12 θ z = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [partialSecond12, cylinderPatch12]

private lemma partialFirst_bottom (r θ : ℝ) :
    partialFirst12 bottomPatch12 r θ = ![Real.cos θ, Real.sin θ, 0] := by
  funext i
  fin_cases i <;> simp [partialFirst12, bottomPatch12]

private lemma partialSecond_bottom (r θ : ℝ) :
    partialSecond12 bottomPatch12 r θ =
      ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> simp [partialSecond12, bottomPatch12]

private lemma partialFirst_planeY (x z : ℝ) :
    partialFirst12 planeYPatch12 x z = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [partialFirst12, planeYPatch12]

private lemma partialSecond_planeY (x z : ℝ) :
    partialSecond12 planeYPatch12 x z = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [partialSecond12, planeYPatch12]

private lemma partialFirst_planeX (y z : ℝ) :
    partialFirst12 planeXPatch12 y z = ![0, 1, 0] := by
  funext i
  fin_cases i <;> simp [partialFirst12, planeXPatch12]

private lemma partialSecond_planeX (y z : ℝ) :
    partialSecond12 planeXPatch12 y z = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [partialSecond12, planeXPatch12]

private lemma coneIntegrand12_eq (r θ : ℝ) :
    dot12 (vecField12 (conePatch12 r θ))
        (cross12 (partialFirst12 conePatch12 r θ)
          (partialSecond12 conePatch12 r θ)) =
      r ^ 2 * (-6 * (Real.cos θ) ^ 2 + Real.sin θ) + 4 * r ^ 3 * Real.sin θ := by
  rw [partialFirst_cone, partialSecond_cone]
  unfold dot12 cross12 vecField12 conePatch12
  simp
  ring_nf
  have hmul : 4 * r ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 +
      4 * r ^ 3 * (Real.sin θ) ^ 3 = 4 * r ^ 3 * Real.sin θ := by
    calc
      4 * r ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 +
          4 * r ^ 3 * (Real.sin θ) ^ 3
          = 4 * r ^ 3 * Real.sin θ *
              ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
      _ = 4 * r ^ 3 * Real.sin θ := by
            have hsc : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := by
              rw [add_comm, Real.sin_sq_add_cos_sq θ]
            rw [hsc, mul_one]
  linarith [hmul]

private lemma cylinderIntegrand12_eq (θ z : ℝ) :
    dot12 (vecField12 (cylinderPatch12 θ z))
        (cross12 (partialFirst12 cylinderPatch12 θ z)
          (partialSecond12 cylinderPatch12 θ z)) =
      6 * (Real.cos θ) ^ 2 - Real.sin θ * z := by
  rw [partialFirst_cylinder, partialSecond_cylinder]
  unfold dot12 cross12 vecField12 cylinderPatch12
  simp
  ring

private lemma bottomIntegrand12_eq (r θ : ℝ) :
    dot12 (vecField12 (bottomPatch12 r θ))
        (cross12 (partialSecond12 bottomPatch12 r θ)
          (partialFirst12 bottomPatch12 r θ)) = 0 := by
  rw [partialFirst_bottom, partialSecond_bottom]
  unfold dot12 cross12 vecField12 bottomPatch12
  simp

private lemma planeYIntegrand12_eq (x z : ℝ) :
    dot12 (vecField12 (planeYPatch12 x z))
        (cross12 (partialFirst12 planeYPatch12 x z)
          (partialSecond12 planeYPatch12 x z)) = x + z := by
  rw [partialFirst_planeY, partialSecond_planeY]
  unfold dot12 cross12 vecField12 planeYPatch12
  simp

private lemma planeXIntegrand12_eq (y z : ℝ) :
    dot12 (vecField12 (planeXPatch12 y z))
        (cross12 (partialSecond12 planeXPatch12 y z)
          (partialFirst12 planeXPatch12 y z)) = -y := by
  rw [partialFirst_planeX, partialSecond_planeX]
  unfold dot12 cross12 vecField12 planeXPatch12
  simp

private lemma coneFlux12_eq : coneFlux12 = 4 / 3 - Real.pi / 2 := by
  unfold coneFlux12
  have hcongr :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ r in (0 : ℝ)..1,
          dot12 (vecField12 (conePatch12 r θ))
            (cross12 (partialFirst12 conePatch12 r θ)
              (partialSecond12 conePatch12 r θ))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ r in (0 : ℝ)..1,
          r ^ 2 * (-6 * (Real.cos θ) ^ 2 + Real.sin θ) +
            4 * r ^ 3 * Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro r _
    exact coneIntegrand12_eq r θ
  rw [hcongr]
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..1,
        r ^ 2 * (-6 * (Real.cos θ) ^ 2 + Real.sin θ) +
          4 * r ^ 3 * Real.sin θ) =
        -2 * (Real.cos θ) ^ 2 + (4 / 3) * Real.sin θ := by
    intro θ
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
      ring
    · exact (by fun_prop : Continuous fun r : ℝ =>
        r ^ 2 * (-6 * (Real.cos θ) ^ 2 + Real.sin θ)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun r : ℝ =>
        4 * r ^ 3 * Real.sin θ).intervalIntegrable _ _
  have houter :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ r in (0 : ℝ)..1,
          r ^ 2 * (-6 * (Real.cos θ) ^ 2 + Real.sin θ) +
            4 * r ^ 3 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        -2 * (Real.cos θ) ^ 2 + (4 / 3) * Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [houter]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_cos_sq, integral_sin]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
    norm_num
    ring
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      -2 * (Real.cos θ) ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      (4 / 3) * Real.sin θ).intervalIntegrable _ _

private lemma cylinderFlux12_eq : cylinderFlux12 = 3 * Real.pi / 2 - 1 / 2 := by
  unfold cylinderFlux12
  have hcongr :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ z in (0 : ℝ)..1,
          dot12 (vecField12 (cylinderPatch12 θ z))
            (cross12 (partialFirst12 cylinderPatch12 θ z)
              (partialSecond12 cylinderPatch12 θ z))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ z in (0 : ℝ)..1,
          6 * (Real.cos θ) ^ 2 - Real.sin θ * z := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro z _
    exact cylinderIntegrand12_eq θ z
  rw [hcongr]
  have hinner : ∀ θ : ℝ,
      (∫ z in (0 : ℝ)..1, 6 * (Real.cos θ) ^ 2 - Real.sin θ * z) =
        6 * (Real.cos θ) ^ 2 - (1 / 2) * Real.sin θ := by
    intro θ
    rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring
    · exact (by fun_prop : Continuous fun z : ℝ => 6 * (Real.cos θ) ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun z : ℝ =>
        Real.sin θ * z).intervalIntegrable _ _
  have houter :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ z in (0 : ℝ)..1, 6 * (Real.cos θ) ^ 2 - Real.sin θ * z) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        6 * (Real.cos θ) ^ 2 - (1 / 2) * Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [houter]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_cos_sq, integral_sin]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
    norm_num
    ring
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      6 * (Real.cos θ) ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      (1 / 2) * Real.sin θ).intervalIntegrable _ _

private lemma bottomFlux12_eq : bottomFlux12 = 0 := by
  unfold bottomFlux12
  have hcongr :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ r in (0 : ℝ)..1,
          dot12 (vecField12 (bottomPatch12 r θ))
            (cross12 (partialSecond12 bottomPatch12 r θ)
              (partialFirst12 bottomPatch12 r θ))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ r in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro r _
    exact bottomIntegrand12_eq r θ
  rw [hcongr]
  simp

private lemma planeYFlux12_eq : planeYFlux12 = 1 / 2 := by
  unfold planeYFlux12
  have hcongr :
      (∫ x in (0 : ℝ)..1,
        ∫ z in (0 : ℝ)..x,
          dot12 (vecField12 (planeYPatch12 x z))
            (cross12 (partialFirst12 planeYPatch12 x z)
              (partialSecond12 planeYPatch12 x z))) =
      ∫ x in (0 : ℝ)..1,
        ∫ z in (0 : ℝ)..x, x + z := by
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro z _
    exact planeYIntegrand12_eq x z
  rw [hcongr]
  have hinner : ∀ x : ℝ, (∫ z in (0 : ℝ)..x, x + z) = (3 / 2) * x ^ 2 := by
    intro x
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, integral_id]
      norm_num
      ring
    · exact (by fun_prop : Continuous fun z : ℝ => x).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun z : ℝ => z).intervalIntegrable _ _
  have houter :
      (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..x, x + z) =
      ∫ x in (0 : ℝ)..1, (3 / 2) * x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hinner x
  rw [houter]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma planeXFlux12_eq : planeXFlux12 = -1 / 3 := by
  unfold planeXFlux12
  have hcongr :
      (∫ y in (0 : ℝ)..1,
        ∫ z in (0 : ℝ)..y,
          dot12 (vecField12 (planeXPatch12 y z))
            (cross12 (partialSecond12 planeXPatch12 y z)
              (partialFirst12 planeXPatch12 y z))) =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, -y := by
    apply intervalIntegral.integral_congr
    intro y _
    apply intervalIntegral.integral_congr
    intro z _
    exact planeXIntegrand12_eq y z
  rw [hcongr]
  have hinner : ∀ y : ℝ, (∫ z in (0 : ℝ)..y, -y) = -y ^ 2 := by
    intro y
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have houter :
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, -y) =
      ∫ y in (0 : ℝ)..1, -y ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hinner y
  rw [houter]
  rw [show (fun y : ℝ => -y ^ 2) = fun y : ℝ => (-1 : ℝ) * y ^ 2 by
    funext y
    ring]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem p12 : p12_stmt := by
  unfold p12_stmt flux12
  rw [coneFlux12_eq, cylinderFlux12_eq, bottomFlux12_eq, planeYFlux12_eq,
    planeXFlux12_eq]
  ring

end

end awesome_exams.ma127.final.y2019_spring.p12
