module

public import awesome_exams.ma203a.final.y2022_fall_a.p2.statement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_a.p2

@[expose] public section

private lemma partialDeriv_of_eq {j : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    {g : ℝ → ℝ} {c : ℝ}
    (hfg : (fun t => f (Function.update p j t)) = g)
    (hg : HasDerivAt g c (p j)) : partialDeriv j f p = c := by
  rw [partialDeriv, hfg]
  exact hg.deriv

private lemma pd_F0_0 (p : Fin 3 → ℝ) :
    partialDeriv 0 (fun q => F q 0) p = Real.exp (-p 1) - Real.exp (-p 0) := by
  apply partialDeriv_of_eq (g := fun t => t * Real.exp (-p 1) + Real.exp (-t))
  · funext t
    simp [F, Function.update]
  · have h1 : HasDerivAt (fun t => t * Real.exp (-p 1)) (Real.exp (-p 1)) (p 0) := by
      simpa using (hasDerivAt_id (p 0)).mul_const (Real.exp (-p 1))
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-p 0)) (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).neg).exp
    exact h1.add h2

private lemma pd_F1_1 (p : Fin 3 → ℝ) :
    partialDeriv 1 (fun q => F q 1) p = Real.exp (-p 2) - Real.exp (-p 1) := by
  apply partialDeriv_of_eq (g := fun t => t * Real.exp (-p 2) + Real.exp (-t))
  · funext t
    simp [F, Function.update]
  · have h1 : HasDerivAt (fun t => t * Real.exp (-p 2)) (Real.exp (-p 2)) (p 1) := by
      simpa using (hasDerivAt_id (p 1)).mul_const (Real.exp (-p 2))
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-p 1)) (p 1) := by
      simpa using ((hasDerivAt_id (p 1)).neg).exp
    exact h1.add h2

private lemma pd_F2_2 (p : Fin 3 → ℝ) :
    partialDeriv 2 (fun q => F q 2) p = Real.exp (-p 0) - Real.exp (-p 2) := by
  apply partialDeriv_of_eq (g := fun t => t * Real.exp (-p 0) + Real.exp (-t))
  · funext t
    simp [F, Function.update]
  · have h1 : HasDerivAt (fun t => t * Real.exp (-p 0)) (Real.exp (-p 0)) (p 2) := by
      simpa using (hasDerivAt_id (p 2)).mul_const (Real.exp (-p 0))
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-p 2)) (p 2) := by
      simpa using ((hasDerivAt_id (p 2)).neg).exp
    exact h1.add h2

private lemma pd_G2_1 (p : Fin 3 → ℝ) :
    partialDeriv 1 (fun q => vecPotential q 2) p = 0 := by
  apply partialDeriv_of_eq (g := fun _ => 0)
  · funext t
    simp [vecPotential, Function.update]
  · exact hasDerivAt_const (p 1) 0

private lemma pd_G2_0 (p : Fin 3 → ℝ) :
    partialDeriv 0 (fun q => vecPotential q 2) p = 0 := by
  apply partialDeriv_of_eq (g := fun _ => 0)
  · funext t
    simp [vecPotential, Function.update]
  · exact hasDerivAt_const (p 0) 0

private lemma pd_G1_2 (p : Fin 3 → ℝ) :
    partialDeriv 2 (fun q => vecPotential q 1) p =
      -(p 0 * Real.exp (-p 1)) - Real.exp (-p 0) := by
  apply partialDeriv_of_eq
    (g := fun t => p 0 - p 0 * t * Real.exp (-p 1) - t * Real.exp (-p 0))
  · funext t
    simp [vecPotential, Function.update]
  · have h0 : HasDerivAt (fun _ : ℝ => p 0) 0 (p 2) := hasDerivAt_const (p 2) (p 0)
    have h1 : HasDerivAt (fun t => p 0 * t * Real.exp (-p 1)) (p 0 * Real.exp (-p 1)) (p 2) := by
      simpa using ((hasDerivAt_const (p 2) (p 0)).mul (hasDerivAt_id (p 2))).mul_const
        (Real.exp (-p 1))
    have h2 : HasDerivAt (fun t => t * Real.exp (-p 0)) (Real.exp (-p 0)) (p 2) := by
      simpa using (hasDerivAt_id (p 2)).mul_const (Real.exp (-p 0))
    convert (h0.sub h1).sub h2 using 1
    ring

private lemma pd_G0_2 (p : Fin 3 → ℝ) :
    partialDeriv 2 (fun q => vecPotential q 0) p =
      p 1 * Real.exp (-p 2) + Real.exp (-p 1) := by
  apply partialDeriv_of_eq
    (g := fun t => p 1 - p 1 * Real.exp (-t) + t * Real.exp (-p 1))
  · funext t
    simp [vecPotential, Function.update]
  · have h0 : HasDerivAt (fun _ : ℝ => p 1) 0 (p 2) := hasDerivAt_const (p 2) (p 1)
    have h1 : HasDerivAt (fun t => p 1 * Real.exp (-t)) (-(p 1 * Real.exp (-(p 2)))) (p 2) := by
      simpa [Pi.mul_def] using (hasDerivAt_const (p 2) (p 1)).mul ((hasDerivAt_id (p 2)).neg.exp)
    have h2 : HasDerivAt (fun t => t * Real.exp (-p 1)) (Real.exp (-p 1)) (p 2) := by
      simpa using (hasDerivAt_id (p 2)).mul_const (Real.exp (-p 1))
    convert (h0.sub h1).add h2 using 1
    ring

private lemma pd_G1_0 (p : Fin 3 → ℝ) :
    partialDeriv 0 (fun q => vecPotential q 1) p =
      1 - p 2 * Real.exp (-p 1) + p 2 * Real.exp (-p 0) := by
  apply partialDeriv_of_eq
    (g := fun t => t - t * p 2 * Real.exp (-p 1) - p 2 * Real.exp (-t))
  · funext t
    simp [vecPotential, Function.update]
  · have h1 : HasDerivAt (fun t => t * p 2 * Real.exp (-p 1))
        (p 2 * Real.exp (-p 1)) (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).mul_const (p 2)).mul_const (Real.exp (-p 1))
    have h2 : HasDerivAt (fun t => p 2 * Real.exp (-t)) (-(p 2 * Real.exp (-(p 0)))) (p 0) := by
      simpa [Pi.mul_def] using (hasDerivAt_const (p 0) (p 2)).mul ((hasDerivAt_id (p 0)).neg.exp)
    convert ((hasDerivAt_id (p 0)).sub h1).sub h2 using 1
    · funext t
      simp
    · ring

private lemma pd_G0_1 (p : Fin 3 → ℝ) :
    partialDeriv 1 (fun q => vecPotential q 0) p =
      1 - Real.exp (-p 2) - p 2 * Real.exp (-p 1) := by
  apply partialDeriv_of_eq
    (g := fun t => t - t * Real.exp (-p 2) + p 2 * Real.exp (-t))
  · funext t
    simp [vecPotential, Function.update]
  · have h1 : HasDerivAt (fun t => t * Real.exp (-p 2)) (Real.exp (-p 2)) (p 1) := by
      simpa using (hasDerivAt_id (p 1)).mul_const (Real.exp (-p 2))
    have h2 : HasDerivAt (fun t => p 2 * Real.exp (-t)) (-(p 2 * Real.exp (-(p 1)))) (p 1) := by
      simpa [Pi.mul_def] using (hasDerivAt_const (p 1) (p 2)).mul ((hasDerivAt_id (p 1)).neg.exp)
    convert ((hasDerivAt_id (p 1)).sub h1).add h2 using 1
    funext t
    simp

theorem p2 : p2_stmt := by
  constructor
  · intro p
    rw [divV, pd_F0_0, pd_F1_1, pd_F2_2]
    ring
  · intro p
    funext i
    fin_cases i <;>
      simp [curlV, F, pd_G2_1, pd_G2_0, pd_G1_2, pd_G0_2, pd_G1_0, pd_G0_1] <;> ring

end

end awesome_exams.ma203a.final.y2022_fall_a.p2
