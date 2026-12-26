module

public import awesome_exams.ma103.midterm.y2023_fall.p1_5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_5

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  intro n hn A B hA hAB
  by_contra hnot
  push Not at hnot
  have hle := Matrix.rank_le_width B
  have hBn : B.rank = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hBs : Function.Surjective B.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hBn
  apply hA
  apply Matrix.mulVec_injective (a₁ := A) (a₂ := (0 : Matrix (Fin n) (Fin n) ℝ))
  funext x
  obtain ⟨y, hy⟩ := hBs x
  have h1 : A.mulVec (B.mulVec y) = (A * B).mulVec y := Matrix.mulVec_mulVec y A B
  rw [hy, hAB] at h1
  simpa using h1

end

end awesome_exams.ma103.midterm.y2023_fall.p1_5
