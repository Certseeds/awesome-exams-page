module

public import awesome_exams.ma127.midterm.y2019_spring.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p7

@[expose] public section

private noncomputable def vel7 (t : ℝ) : Fin 3 → ℝ :=
  ![t + Real.sqrt 3 / 3, 2 * t - Real.sqrt 3 / 3, t + 5 * Real.sqrt 3 / 3]

private lemma hasDerivAt_r7_zero (t : ℝ) :
    HasDerivAt (fun s : ℝ => r7 s 0) (t + Real.sqrt 3 / 3) t := by
  have hfun : (fun s : ℝ => r7 s 0) =
      fun s : ℝ => s ^ 2 / 2 + (Real.sqrt 3 / 3) * s + 1 := by
    funext s
    simp [r7]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    convert h using 1
    · funext s
      ring
    · norm_num
      ring
  have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt 3 / 3) * s)
      (Real.sqrt 3 / 3) t :=
    by simpa using (hasDerivAt_id' (x := t)).const_mul (Real.sqrt 3 / 3)
  have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) t :=
    hasDerivAt_const t 1
  have h := (h1.add h2).add h3
  convert h using 1
  ring

private lemma hasDerivAt_r7_one (t : ℝ) :
    HasDerivAt (fun s : ℝ => r7 s 1) (2 * t - Real.sqrt 3 / 3) t := by
  have hfun : (fun s : ℝ => r7 s 1) =
      fun s : ℝ => s ^ 2 - (Real.sqrt 3 / 3) * s := by
    funext s
    simp [r7]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num
  have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt 3 / 3) * s)
      (Real.sqrt 3 / 3) t :=
    by simpa using (hasDerivAt_id' (x := t)).const_mul (Real.sqrt 3 / 3)
  have h := h1.sub h2
  convert h using 1

private lemma hasDerivAt_r7_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => r7 s 2)
      (t + 5 * Real.sqrt 3 / 3) t := by
  have hfun : (fun s : ℝ => r7 s 2) =
      fun s : ℝ => s ^ 2 / 2 + (5 * Real.sqrt 3 / 3) * s - 2 := by
    funext s
    simp [r7]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    convert h using 1
    · funext s
      ring
    · norm_num
      ring
  have h2 : HasDerivAt (fun s : ℝ => (5 * Real.sqrt 3 / 3) * s)
      (5 * Real.sqrt 3 / 3) t :=
    by simpa using (hasDerivAt_id' (x := t)).const_mul (5 * Real.sqrt 3 / 3)
  have h3 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) (0 : ℝ) t :=
    hasDerivAt_const t 2
  have h := (h1.add h2).sub h3
  convert h using 1
  ring

private lemma hasDerivAt_r7 (t : ℝ) : HasDerivAt r7 (vel7 t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [vel7] using hasDerivAt_r7_zero t
  · simpa [vel7] using hasDerivAt_r7_one t
  · simpa [vel7] using hasDerivAt_r7_two t

private lemma deriv_r7 : deriv r7 = vel7 := by
  funext t
  exact (hasDerivAt_r7 t).deriv

private lemma hasDerivAt_vel7_zero (t : ℝ) :
    HasDerivAt (fun s : ℝ => vel7 s 0) (1 : ℝ) t := by
  have hfun : (fun s : ℝ => vel7 s 0) = fun s : ℝ => s + Real.sqrt 3 / 3 := by
    funext s
    simp [vel7]
  rw [hfun]
  have h := (hasDerivAt_id' (x := t)).add_const (Real.sqrt 3 / 3)
  simpa using h

private lemma hasDerivAt_vel7_one (t : ℝ) :
    HasDerivAt (fun s : ℝ => vel7 s 1) (2 : ℝ) t := by
  have hfun : (fun s : ℝ => vel7 s 1) = fun s : ℝ => 2 * s - Real.sqrt 3 / 3 := by
    funext s
    simp [vel7]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) t := by
    simpa using (hasDerivAt_id' (x := t)).const_mul (2 : ℝ)
  have h := h1.sub_const (Real.sqrt 3 / 3)
  simpa using h

private lemma hasDerivAt_vel7_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => vel7 s 2) (1 : ℝ) t := by
  have hfun : (fun s : ℝ => vel7 s 2) = fun s : ℝ => s + 5 * Real.sqrt 3 / 3 := by
    funext s
    simp [vel7]
  rw [hfun]
  have h := (hasDerivAt_id' (x := t)).add_const (5 * Real.sqrt 3 / 3)
  simpa using h

private lemma hasDerivAt_vel7 (t : ℝ) : HasDerivAt vel7 acc7 t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [acc7] using hasDerivAt_vel7_zero t
  · simpa [acc7] using hasDerivAt_vel7_one t
  · simpa [acc7] using hasDerivAt_vel7_two t

private lemma deriv_vel7 (t : ℝ) : deriv vel7 t = acc7 :=
  (hasDerivAt_vel7 t).deriv

private lemma deriv_deriv_r7 (t : ℝ) : deriv (deriv r7) t = acc7 := by
  rw [deriv_r7]
  exact deriv_vel7 t

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity

set_option linter.flexible false in
private lemma norm3_vel7_zero : norm3 (vel7 0) = 3 := by
  simp [norm3, vel7, Fin.sum_univ_three]
  have hinside :
      (Real.sqrt 3 / 3) ^ 2 + (Real.sqrt 3 / 3) ^ 2 +
        (5 * Real.sqrt 3 / 3) ^ 2 = 9 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [h3]
  rw [hinside]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem p7 : p7_stmt := by
  constructor
  · simp [r7, point7]
  constructor
  · refine ⟨Real.sqrt 3 / 3, sqrt3_pos, ?_, ?_⟩
    · rw [deriv_r7]
      ext i
      fin_cases i
      · simp [vel7, dir7]
      · simp [vel7, dir7]
      · simp [vel7, dir7]
        ring
    · rw [deriv_r7]
      exact norm3_vel7_zero
  · intro t
    exact deriv_deriv_r7 t

end

end awesome_exams.ma127.midterm.y2019_spring.p7
