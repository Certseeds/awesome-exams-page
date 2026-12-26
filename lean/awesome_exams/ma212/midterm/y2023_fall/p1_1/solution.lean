module

public import awesome_exams.ma212.midterm.y2023_fall.p1_1.statement
import Aesop.Main
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_1

open MeasureTheory

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro Ω _ P _ A B hA hB hindep hEq hUnion
  unfold indep11 at hindep
  let p := P.real A
  let q := P.real B
  have hAsdiff : P.real (A ∩ Bᶜ) = p - P.real (A ∩ B) := by
    have h := measureReal_inter_add_sdiff (μ := P) (s := A) (t := B) hB
    rw [Set.sdiff_eq] at h
    dsimp [p]
    linarith
  have hBsdiff : P.real (Aᶜ ∩ B) = q - P.real (A ∩ B) := by
    have h := measureReal_inter_add_sdiff (μ := P) (s := B) (t := A) hA
    have hcomm : B ∩ A = A ∩ B := Set.inter_comm B A
    have hcomm2 : B \ A = Aᶜ ∩ B := by
      ext x; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hcomm, hcomm2] at h
    dsimp [q]
    linarith
  have hpq : p = q := by linarith
  have hUnion' : p + q - P.real (A ∩ B) = 8 / 9 := by
    have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
    dsimp [p, q]
    linarith
  have hInter : P.real (A ∩ B) = p ^ 2 := by
    have h := hindep
    change P.real (A ∩ B) = P.real A * P.real B at h
    rw [show P.real A = p from rfl, show P.real B = q from rfl, ← hpq] at h
    simpa [sq] using h
  have heq : 2 * p - p ^ 2 = 8 / 9 := by
    rw [hpq, hInter] at hUnion'
    linarith
  have hp_le : p ≤ 1 := by
    rw [show p = P.real A from rfl, ← probReal_univ (μ := P)]
    exact measureReal_mono (μ := P) (Set.subset_univ A)
  have hfac : (p - 2 / 3) * (p - 4 / 3) = 0 := by nlinarith [heq]
  rcases mul_eq_zero.mp hfac with h | h
  · change p = 2 / 3
    linarith
  · linarith

end

end awesome_exams.ma212.midterm.y2023_fall.p1_1
