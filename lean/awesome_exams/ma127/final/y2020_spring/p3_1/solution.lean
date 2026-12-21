module

public import awesome_exams.ma127.final.y2020_spring.p3_1.statement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p3_1

public section

private lemma grad3_1_eq (p : Fin 3 → ℝ) :
    grad3_1 p = ![2 * p 0, -4 * p 1, 2 * p 2] := by
  have hdx : HasDerivAt (fun t : ℝ => surface3_1 ![t, p 1, p 2]) (2 * p 0) (p 0) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 0) (p 0) := by
      simpa using hasDerivAt_pow 2 (p 0)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * p 1 ^ 2 + p 2 ^ 2 - 2) (2 * p 0) (p 0) :=
      ((h1.sub_const (2 * p 1 ^ 2)).add_const (p 2 ^ 2)).sub_const 2
    convert h2 using 1
    funext t
    simp [surface3_1]
  have hdy : HasDerivAt (fun t : ℝ => surface3_1 ![p 0, t, p 2]) (-4 * p 1) (p 1) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 1) (p 1) := by
      simpa using hasDerivAt_pow 2 (p 1)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * p 1)) (p 1) :=
      h1.const_mul 2
    have h3 : HasDerivAt (fun t : ℝ => p 0 ^ 2 - 2 * t ^ 2 + p 2 ^ 2 - 2)
        (-(2 * (2 * p 1))) (p 1) :=
      ((h2.const_sub (p 0 ^ 2)).add_const (p 2 ^ 2)).sub_const 2
    convert h3 using 1
    · funext t
      simp [surface3_1]
    · ring
  have hdz : HasDerivAt (fun t : ℝ => surface3_1 ![p 0, p 1, t]) (2 * p 2) (p 2) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    have h2 : HasDerivAt (fun t : ℝ => p 0 ^ 2 - 2 * p 1 ^ 2 + t ^ 2 - 2) (2 * p 2) (p 2) :=
      (h1.const_add (p 0 ^ 2 - 2 * p 1 ^ 2)).sub_const 2
    convert h2 using 1
    funext t
    simp [surface3_1]
  unfold grad3_1
  rw [hdx.deriv, hdy.deriv, hdz.deriv]

theorem p3_1 : p3_1_stmt := by
  intro d
  constructor
  · rintro ⟨p, lam, hsurf, hplane, _hlam, hgrad⟩
    rw [grad3_1_eq] at hgrad
    have hx : 2 * p 0 = lam := by
      simpa using congr_fun hgrad 0
    have hy : -4 * p 1 = -lam := by
      simpa using congr_fun hgrad 1
    have hz : 2 * p 2 = 2 * lam := by
      have h := congr_fun hgrad 2
      simp at h
      linarith
    have hsurf' : p 0 ^ 2 - 2 * p 1 ^ 2 + p 2 ^ 2 = 2 := by
      unfold surface3_1 at hsurf
      linarith
    have hx' : p 0 = lam / 2 := by linarith
    have hy' : p 1 = lam / 4 := by linarith
    have hz' : p 2 = lam := by linarith
    have hlam : lam ^ 2 = (16 : ℝ) / 9 := by
      rw [hx', hy', hz'] at hsurf'
      field_simp at hsurf'
      linarith
    have hd' : d = 9 * lam / 4 := by
      rw [← hplane, hx', hy', hz']
      ring
    have hlam2 : lam = 4 / 3 ∨ lam = -(4 / 3) := by
      have : (lam - 4 / 3) * (lam + 4 / 3) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hlam2 with h | h <;> rw [hd', h] <;> norm_num
  · intro hd
    rcases hd with rfl | rfl
    · refine ⟨![2 / 3, 1 / 3, 4 / 3], 4 / 3, ?_, ?_, ?_, ?_⟩
      · unfold surface3_1; norm_num
      · norm_num
      · norm_num
      · rw [grad3_1_eq]
        funext i
        fin_cases i <;> norm_num
    · refine ⟨![-(2 / 3), -(1 / 3), -(4 / 3)], -(4 / 3), ?_, ?_, ?_, ?_⟩
      · unfold surface3_1; norm_num
      · norm_num
      · norm_num
      · rw [grad3_1_eq]
        funext i
        fin_cases i <;> norm_num

end

end awesome_exams.ma127.final.y2020_spring.p3_1
