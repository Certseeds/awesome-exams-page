module

public import awesome_exams.ma103.midterm.y2024_fall.p1_5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_5

open scoped Matrix

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  intro n A hA
  have hidem : A * A = A := by simpa [pow_two] using hA
  have hrange_neg : (A - 1).mulVecLin.range = (1 - A).mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨-x, ?_⟩
      have hx' : A.mulVec x - x = y := by simpa [Matrix.sub_mulVec] using hx
      change (1 - A).mulVec (-x) = y
      rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [← hx']
      abel
    · rintro ⟨x, hx⟩
      refine ⟨-x, ?_⟩
      have hx' : x - A.mulVec x = y := by simpa [Matrix.sub_mulVec] using hx
      change (A - 1).mulVec (-x) = y
      rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [← hx']
      abel
  have hrank_eq : Matrix.rank (A - 1) = Module.finrank ℝ ↥(1 - A).mulVecLin.range := by
    unfold Matrix.rank
    rw [hrange_neg]
  rw [hrank_eq]
  unfold Matrix.rank
  have hsup : A.mulVecLin.range ⊔ (1 - A).mulVecLin.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    apply Submodule.mem_sup.mpr
    refine ⟨A.mulVec x, ⟨x, rfl⟩, (1 - A).mulVec x, ⟨x, rfl⟩, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hTker : (1 - A).mulVecLin.range ≤ LinearMap.ker A.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change A.mulVec ((1 - A).mulVec x) = 0
    rw [Matrix.mulVec_mulVec]
    have hmul : A * (1 - A) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hidem, sub_self]
    rw [hmul, Matrix.zero_mulVec]
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hdom] at hnull
  have h1 : Module.finrank ℝ ↥((1 - A).mulVecLin.range) ≤
      Module.finrank ℝ ↥(LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hTker
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range (1 - A).mulVecLin.range
  rw [hsup] at h2
  have h3 : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Fin n → ℝ)) = n := by simp
  rw [h3] at h2
  omega

end

end awesome_exams.ma103.midterm.y2024_fall.p1_5
