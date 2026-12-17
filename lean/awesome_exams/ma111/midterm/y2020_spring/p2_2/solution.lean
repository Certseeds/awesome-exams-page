module

public import awesome_exams.ma111.midterm.y2020_spring.p2_2.statement
-- 开发期可加其他 import，后续精简
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_2

open Polynomial

public section

/-- 若 `P` 的次数不超过 `m`，则 `X * P''` 的次数不超过 `m - 1`。 -/
private lemma X_mul_derivative_derivative_mem_degreeLE {K : Type*} [Field K] (m : ℕ) {P : K[X]}
    (hP : P ∈ Polynomial.degreeLE K (m : WithBot ℕ)) :
    X * derivative (derivative P) ∈ Polynomial.degreeLE K ((m - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  rw [Polynomial.degree_le_iff_coeff_zero] at hP ⊢
  intro j hj
  have hjlt : (m - 1 : ℕ) < j := WithBot.coe_lt_coe.mp hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have hzero : P.coeff (j' + 2) = 0 := by
    apply hP
    have h2 : m < j' + 2 := by omega
    exact_mod_cast h2
  rw [hzero]
  simp

/-- `A` 的迭代把 `V K n` 中元素依次压入次数不超过 `n - t` 的子空间（`t ≤ n`）。 -/
private lemma A_pow_mem {K : Type*} [Field K] (n : ℕ) :
    ∀ (t : ℕ), t ≤ n → ∀ (P : V K n),
      (((A K n) ^ t) P : K[X]) ∈ Polynomial.degreeLE K ((n - t : ℕ) : WithBot ℕ) := by
  intro t
  induction t with
  | zero =>
      intro _ P
      simp
  | succ t ih =>
      intro ht P
      have ht' : t ≤ n := by omega
      have hP : (((A K n) ^ t) P : K[X]) ∈ Polynomial.degreeLE K ((n - t : ℕ) : WithBot ℕ) :=
        ih ht' P
      have hstep : (((A K n) ^ (t + 1)) P : K[X]) =
          X * derivative (derivative ((((A K n) ^ t) P : V K n) : K[X])) := by
        rw [pow_succ']
        rfl
      rw [hstep]
      have hsub : n - (t + 1) = (n - t) - 1 := by omega
      rw [hsub]
      exact X_mul_derivative_derivative_mem_degreeLE (n - t) hP

theorem p2_2 : p2_2_stmt := by
  intro K _ n
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  have hQ := A_pow_mem (K := K) n n le_rfl P
  have hQdeg : ((((A K n) ^ n) P : V K n) : K[X]).degree ≤ 0 := by
    simpa using (Polynomial.mem_degreeLE.mp hQ)
  have hconst : ((((A K n) ^ n) P : V K n) : K[X]) =
      Polynomial.C (((((A K n) ^ n) P : V K n) : K[X]).coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero hQdeg
  rw [pow_succ']
  change X * derivative (derivative ((((A K n) ^ n) P : V K n) : K[X])) = 0
  rw [hconst]
  simp

end

end awesome_exams.ma111.midterm.y2020_spring.p2_2
