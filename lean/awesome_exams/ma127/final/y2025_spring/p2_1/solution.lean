module

public import awesome_exams.ma127.final.y2025_spring.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p2_1

public section

private lemma partial21_0 : partial21 0 point21 = 2 := by
  unfold partial21
  have hslice :
      (fun t : ℝ => F21 (Function.update point21 0 (point21 0 + t))) =
        fun t : ℝ => (1 + t) ^ 2 - 1 := by
    funext t
    simp [F21, point21, Function.update]
  rw [hslice]
  have hd : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := h1.pow 2
    have h3 := h2.sub_const 1
    convert h3 using 1
    norm_num
  exact hd.deriv

private lemma partial21_1 : partial21 1 point21 = -1 := by
  unfold partial21
  have hslice :
      (fun t : ℝ => F21 (Function.update point21 1 (point21 1 + t))) =
        fun t : ℝ => -Real.sin t + t ^ 2 * (1 - Real.sin 1) := by
    funext t
    simp [F21, point21, Function.update]
    ring
  rw [hslice]
  have hd : HasDerivAt (fun t : ℝ => -Real.sin t + t ^ 2 * (1 - Real.sin 1)) (-1) 0 := by
    have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos 0) 0 :=
      Real.hasDerivAt_sin 0
    have h1 : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos 0) 0 := hsin.neg
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * 0) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - Real.sin 1))
        ((2 * 0) * (1 - Real.sin 1)) 0 := hsq.mul_const _
    have hsum := h1.add h2
    convert hsum using 1
    norm_num
  exact hd.deriv

private lemma partial21_2 : partial21 2 point21 = -1 := by
  unfold partial21
  have hslice :
      (fun t : ℝ => F21 (Function.update point21 2 (point21 2 + t))) =
        fun t : ℝ => -t := by
    funext t
    simp [F21, point21, Function.update]
  rw [hslice]
  have hd : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).neg
    simpa [Pi.neg_def] using h
  exact hd.deriv

private lemma gradF21_point21 : gradF21 point21 = ![2, -1, -1] := by
  funext i
  fin_cases i
  · simp [gradF21, partial21_0]
  · simp [gradF21, partial21_1]
  · simp [gradF21, partial21_2]

theorem p2_1 : p2_1_stmt := by
  refine ⟨?_, gradF21_point21, ?_⟩
  · simp [F21, point21]
  · intro q
    unfold tangentPlane21
    rw [gradF21_point21]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, point21, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro h <;> linarith

end

end awesome_exams.ma127.final.y2025_spring.p2_1
