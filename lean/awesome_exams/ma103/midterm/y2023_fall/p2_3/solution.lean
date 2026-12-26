module

public import awesome_exams.ma103.midterm.y2023_fall.p2_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_3

open scoped Matrix

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  have hdet : ∀ a : ℝ, (matA a).det = (a - 1) ^ 3 * (a + 3) := by
    intro a
    simp [matA, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      Matrix.cons_val, Fin.succ]
    ring
  have hrank : ∀ a : ℝ, Matrix.rank (matA a) < 4 ↔ (matA a).det = 0 := by
    intro a
    have hnull := (matA a).mulVecLin.finrank_range_add_finrank_ker
    have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    rw [hdom] at hnull
    have hinj_det : Function.Injective (matA a).mulVecLin ↔ (matA a).det ≠ 0 := by
      rw [show (matA a).mulVecLin = (matA a).mulVec from rfl]
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hkerfin : Module.finrank ℝ (LinearMap.ker (matA a).mulVecLin) = 0 ↔
        (matA a).det ≠ 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, hinj_det]
    rw [Matrix.rank]
    constructor
    · intro h
      by_contra hne
      have hk := hkerfin.mpr hne
      omega
    · intro hdet0
      have hk : Module.finrank ℝ (LinearMap.ker (matA a).mulVecLin) ≠ 0 := fun hz =>
        (hkerfin.mp hz) hdet0
      omega
  intro a
  rw [hrank a, hdet a]
  constructor
  · intro hprod
    rcases mul_eq_zero.mp hprod with h1 | h1
    · left
      have : a - 1 = 0 := pow_eq_zero_iff (n := 3) (by decide) |>.mp h1
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> ring

end

end awesome_exams.ma103.midterm.y2023_fall.p2_3
