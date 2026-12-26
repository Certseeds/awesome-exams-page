module

public import awesome_exams.ma203a.final.y2022_fall_b.p2.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_b.p2

@[expose] public section

private lemma partialDeriv_of_eq {j : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    {g : ℝ → ℝ} {c : ℝ}
    (hfg : (fun t => f (Function.update p j t)) = g)
    (hg : HasDerivAt g c (p j)) : partialDeriv j f p = c := by
  rw [partialDeriv, hfg]
  exact hg.deriv

private lemma pd_potential_0 (p : Fin 3 → ℝ) :
    partialDeriv 0 potential p = (p 0) ^ 2 + Real.sin (p 1) := by
  apply partialDeriv_of_eq
    (g := fun t => t ^ 3 / 3 + t * Real.sin (p 1) + (p 1 * Real.sin (p 2) + (p 2) ^ 3 / 3))
  · funext t
    simp [potential, Function.update]
    ring
  · have h1 := ((hasDerivAt_id (p 0)).pow 3).div_const (3 : ℝ)
    have h2 := (hasDerivAt_id (p 0)).mul_const (Real.sin (p 1))
    have h3 := hasDerivAt_const (p 0) (p 1 * Real.sin (p 2) + (p 2) ^ 3 / 3)
    convert (h1.add h2).add h3 using 1
    · funext t
      simp [Pi.add_def]
    · simp

private lemma pd_potential_1 (p : Fin 3 → ℝ) :
    partialDeriv 1 potential p = p 0 * Real.cos (p 1) + Real.sin (p 2) := by
  apply partialDeriv_of_eq
    (g := fun t => (p 0) ^ 3 / 3 + p 0 * Real.sin t + t * Real.sin (p 2) + (p 2) ^ 3 / 3)
  · funext t
    simp [potential, Function.update]
  · have h1 := hasDerivAt_const (p 1) ((p 0) ^ 3 / 3)
    have h2 := (Real.hasDerivAt_sin (p 1)).const_mul (p 0)
    have h3 := (hasDerivAt_id (p 1)).mul_const (Real.sin (p 2))
    have h4 := hasDerivAt_const (p 1) ((p 2) ^ 3 / 3)
    convert ((h1.add h2).add h3).add h4 using 1
    · funext t
      simp [Pi.add_def]
    · simp

private lemma pd_potential_2 (p : Fin 3 → ℝ) :
    partialDeriv 2 potential p = p 1 * Real.cos (p 2) + (p 2) ^ 2 := by
  apply partialDeriv_of_eq
    (g := fun t => (p 0) ^ 3 / 3 + p 0 * Real.sin (p 1) + (p 1 * Real.sin t + t ^ 3 / 3))
  · funext t
    simp [potential, Function.update]
    ring
  · have h1 := hasDerivAt_const (p 2) ((p 0) ^ 3 / 3 + p 0 * Real.sin (p 1))
    have h2 := (Real.hasDerivAt_sin (p 2)).const_mul (p 1)
    have h3 := ((hasDerivAt_id (p 2)).pow 3).div_const (3 : ℝ)
    convert (h1.add h2).add h3 using 1
    · funext t
      simp [Pi.add_def, Function.id_def]
      ring
    · simp

theorem p2 : p2_stmt := by
  intro p
  funext j
  fin_cases j <;>
    simp [gradF, vecG, pd_potential_0, pd_potential_1, pd_potential_2]

end

end awesome_exams.ma203a.final.y2022_fall_b.p2
