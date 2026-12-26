module

public import awesome_exams.ma127.midterm.y2024_spring.p3.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p3

@[expose] public section

private lemma deriv_r3 (t : ℝ) :
    deriv r3 t 0 = Real.cos t ∧ deriv r3 t 2 = -Real.sin t := by
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun s : ℝ => r3 s i) t := by
    intro i
    fin_cases i <;> simp [r3]
  have hderiv := deriv_pi hdiff
  constructor
  · have h0 := congrFun hderiv 0
    simpa [r3, Real.deriv_sin] using h0
  · have h2 := congrFun hderiv 2
    simpa [r3, Real.deriv_cos] using h2

set_option linter.flexible false in
theorem p3 : p3_stmt := by
  unfold p3_stmt
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro t ht0 htpi
    have hderiv := deriv_r3 t
    rw [hderiv.1, hderiv.2]
    constructor
    · intro h
      have hcs : Real.cos t = Real.sin t := by linarith
      have hsin : Real.sin t = Real.sin (Real.pi / 2 - t) := by
        rw [Real.sin_pi_div_two_sub]
        exact hcs.symm
      have htmem : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith
      have hsmem : (Real.pi / 2 - t) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith
      have hEq : t = Real.pi / 2 - t := Real.strictMonoOn_sin.injOn htmem hsmem hsin
      linarith
    · intro h
      rw [h, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
  · funext i
    fin_cases i
    · simp [r3, Real.sin_pi_div_four]
    · simp [r3, Real.cos_pi_div_four]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [r3, Real.cos_pi_div_four]

end

end awesome_exams.ma127.midterm.y2024_spring.p3
