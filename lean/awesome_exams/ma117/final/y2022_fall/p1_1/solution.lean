module

public import awesome_exams.ma117.final.y2022_fall.p1_1.statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_1

public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro a b
  constructor
  · intro hcond
    obtain ⟨hf3, hextr⟩ := hcond
    have hlin : 3 * a + b = 8 := by
      unfold f1_1 at hf3
      have hden : (3 : ℝ) ^ 2 - 1 ≠ 0 := by norm_num
      field_simp [hden] at hf3
      linarith
    have hnum : HasDerivAt (fun x : ℝ => a * x + b) a 3 := by
      have h := ((hasDerivAt_id (3 : ℝ)).const_mul a).add_const b
      simpa using h
    have hdenDeriv : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * 3) 3 := by
      have h := (hasDerivAt_pow 2 (3 : ℝ)).sub_const 1
      simpa using h
    have hden : (3 : ℝ) ^ 2 - 1 ≠ 0 := by norm_num
    have hquot := hnum.div hdenDeriv hden
    have hderiv : HasDerivAt (f1_1 a b) ((8 * a - 6 * (3 * a + b)) / 64) 3 := by
      convert hquot using 1
      · ext x
        simp [f1_1]
      · norm_num
        ring
    have hD0 : (8 * a - 6 * (3 * a + b)) / 64 = 0 := by
      rw [← hderiv.deriv]
      exact hextr.deriv_eq_zero
    have ha : a = 6 := by linarith [hD0, hlin]
    have hb : b = -10 := by linarith [hlin, ha]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    have hf3 : f1_1 6 (-10) 3 = 1 := by
      unfold f1_1
      norm_num
    refine ⟨hf3, Or.inr ?_⟩
    change ∀ᶠ x in nhds (3 : ℝ), f1_1 6 (-10) x ≤ f1_1 6 (-10) 3
    rw [hf3]
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    unfold f1_1
    have hden : 0 < x ^ 2 - 1 := by nlinarith
    rw [div_le_one hden]
    nlinarith [sq_nonneg (x - 3)]

end

end awesome_exams.ma117.final.y2022_fall.p1_1
