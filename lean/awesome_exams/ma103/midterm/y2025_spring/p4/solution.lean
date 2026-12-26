module

public import awesome_exams.ma103.midterm.y2025_spring.p4.statement
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p4

private lemma p4_rows_of_sol {lam mu : ℝ} {x : Fin 5 → ℝ}
    (hx : matA.mulVec x = vecB lam mu) :
    x 0 + x 1 + x 2 + x 3 + x 4 = 1 ∧
      3 * x 0 + 2 * x 1 + x 2 + x 3 - 3 * x 4 = lam ∧
      x 1 + 2 * x 2 + 2 * x 3 + 6 * x 4 = 3 ∧
      5 * x 0 + 4 * x 1 + 3 * x 2 + 3 * x 3 - x 4 = mu := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp [matA, vecB, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

@[expose] public section

theorem p4_a1 : p4_a1_stmt := by
  intro lam mu
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨rfl, rfl⟩ := hc
    apply h vecXp
    ext i
    fin_cases i <;> norm_num [matA, vecB, vecXp, Matrix.mulVec, Fin.sum_univ_five]
  · intro h x hx
    obtain ⟨r0, r1, r2, r3⟩ := p4_rows_of_sol hx
    rcases h with h0 | hmu
    · apply h0
      linarith
    · apply hmu
      linarith

theorem p4_a2 : p4_a2_stmt := by
  intro lam mu
  constructor
  · intro hinf
    by_contra hcond
    have hex : ¬ ∃ x : Fin 5 → ℝ, matA.mulVec x = vecB lam mu := by
      intro ⟨x, hx⟩
      obtain ⟨r0, r1, r2, r3⟩ := p4_rows_of_sol hx
      apply hcond
      constructor <;> linarith
    have hempty : {x : Fin 5 → ℝ | matA.mulVec x = vecB lam mu} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hex ⟨x, hx⟩
    rw [hempty] at hinf
    exact hinf Set.finite_empty
  · rintro ⟨rfl, rfl⟩
    apply Set.infinite_of_injective_forall_mem
      (f := fun k : ℝ => vecXp + k • vN1)
    · intro a b hab
      simpa [vN1] using congrFun hab 2
    · intro k
      simp only [Set.mem_ofPred_eq]
      ext i
      fin_cases i <;>
        norm_num [matA, vecB, vecXp, vN1, Matrix.mulVec, Fin.sum_univ_five] <;> ring

theorem p4_b : p4_b_stmt := by
  intro x
  constructor
  · intro hx
    obtain ⟨r0, r1, r2, r3⟩ := p4_rows_of_sol hx
    refine ⟨x 2, x 3, x 4, ?_⟩
    funext j
    fin_cases j <;>
      simp [vecXp, vN1, vN2, vN3] <;> linarith
  · rintro ⟨k₁, k₂, k₃, rfl⟩
    ext i
    fin_cases i <;>
      norm_num [matA, vecB, vecXp, vN1, vN2, vN3, Matrix.mulVec, Fin.sum_univ_five] <;> ring

end

end awesome_exams.ma103.midterm.y2025_spring.p4
