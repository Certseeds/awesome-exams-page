module

public import awesome_exams.ma111.midterm.y2020_spring.p1_1.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_1

public section

/-- If `a • 1 + b • N + c • N ^ 2 = 0` with `N ^ 3 = 0` and `N ^ 2 ≠ 0`, then
`a = b = c = 0`. -/
private lemma scalar_relation_zero {K : Type*} [Field K]
    (N : Matrix (Fin 5) (Fin 5) K) (h3 : N ^ 3 = 0) (h2 : N ^ 2 ≠ 0)
    (a b c : K)
    (h : a • (1 : Matrix (Fin 5) (Fin 5) K) + b • N + c • N ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have sN2 : ∀ x : K, x • N ^ 2 = 0 → x = 0 := by
    intro x hx
    by_contra hxne
    apply h2
    have hx' := congrArg (fun y => x⁻¹ • y) hx
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hxne, one_smul] at hx'
    exact hx'
  have e1 : a • N + b • N ^ 2 = 0 := by
    have hmul := congrArg (fun y => y * N) h
    rw [zero_mul] at hmul
    simpa only [add_mul, smul_mul_assoc, one_mul, ← pow_two, ← pow_succ, h3,
      smul_zero, add_zero] using hmul
  have e2 : a • N ^ 2 = 0 := by
    have hmul := congrArg (fun y => y * N) e1
    rw [zero_mul] at hmul
    simpa only [add_mul, smul_mul_assoc, ← pow_two, ← pow_succ, h3,
      smul_zero, add_zero] using hmul
  have ha : a = 0 := sN2 a e2
  have hb : b • N ^ 2 = 0 := by
    simpa only [ha, zero_smul, zero_add] using e1
  have hb0 : b = 0 := sN2 b hb
  have hc : c • N ^ 2 = 0 := by
    simpa only [ha, hb0, zero_smul, zero_add] using h
  exact ⟨ha, hb0, sN2 c hc⟩

/-- `1, N, N ^ 2` are linearly independent over `K` when `N ^ 3 = 0` and `N ^ 2 ≠ 0`. -/
private lemma linearIndependent_pow_one_two {K : Type*} [Field K]
    (N : Matrix (Fin 5) (Fin 5) K) (h3 : N ^ 3 = 0) (h2 : N ^ 2 ≠ 0) :
    LinearIndependent K (fun i : Fin 3 => N ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • (1 : Matrix (Fin 5) (Fin 5) K) + g 1 • N + g 2 • N ^ 2 = 0 := by
    simpa only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, pow_two] using hg
  obtain ⟨h0, h1, h2'⟩ := scalar_relation_zero N h3 h2 (g 0) (g 1) (g 2) hg'
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2'

theorem p1_1 : p1_1_stmt := by
  intro K _ N h
  obtain ⟨h3, h2⟩ := h
  have hli : LinearIndependent K (fun i : Fin 3 => N ^ (i : ℕ)) :=
    linearIndependent_pow_one_two N h3 h2
  exact minpoly.eq_of_linearIndependent K N (p := Polynomial.X ^ 3) (Polynomial.monic_X_pow 3)
    (by simpa only [Polynomial.aeval_X_pow] using h3) 3 (Polynomial.degree_X_pow 3) hli

end

end awesome_exams.ma111.midterm.y2020_spring.p1_1
