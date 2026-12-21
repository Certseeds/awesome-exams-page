module

public import awesome_exams.ma127.final.y2025_spring.p1_1.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p1_1

public section

private lemma partial11_0 :
    partial11 (fun q : P3 => vecF11 q 0) 0 point11 = 1 := by
  unfold partial11
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF11 q 0)
        (Function.update point11 0 (point11 0 + t))) = fun t : ℝ => 1 + t := by
    funext t
    simp [vecF11, point11, Function.update]
  rw [hslice]
  have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  exact hd.deriv

private lemma partial11_1 :
    partial11 (fun q : P3 => vecF11 q 1) 1 point11 = 1 := by
  unfold partial11
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF11 q 1)
        (Function.update point11 1 (point11 1 + t))) = fun t : ℝ => 1 + t := by
    funext t
    simp [vecF11, point11, Function.update]
  rw [hslice]
  have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  exact hd.deriv

private lemma partial11_2 :
    partial11 (fun q : P3 => vecF11 q 2) 2 point11 = 0 := by
  unfold partial11
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF11 q 2)
        (Function.update point11 2 (point11 2 + t))) =
        fun t : ℝ => Real.log (1 + t ^ 2) := by
    funext t
    simp [vecF11, point11, Function.update]
  rw [hslice]
  have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * 0) 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
    simpa using h
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) 0 0 := by
    have h := hinner.log (by norm_num : (1 : ℝ) + (0 : ℝ) ^ 2 ≠ 0)
    simpa [Function.comp_def] using h
  exact hlog.deriv

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt divF11
  rw [Fin.sum_univ_three]
  simp [partial11_0, partial11_1, partial11_2]
  norm_num

end

end awesome_exams.ma127.final.y2025_spring.p1_1
