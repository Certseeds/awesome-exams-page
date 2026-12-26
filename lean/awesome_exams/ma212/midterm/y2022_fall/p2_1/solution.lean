module

public import awesome_exams.ma212.midterm.y2022_fall.p2_1.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_1

open MeasureTheory

@[expose] public section

set_option linter.flexible false in
private lemma placeMeasure21_prob : IsProbabilityMeasure placeMeasure21 := by
  rw [isProbabilityMeasure_iff]
  unfold placeMeasure21
  rw [Measure.uniformOfFinset_apply]
  have huniv : (Finset.univ : Finset (Fin 3 → Fin 4)).card = 64 := by decide
  simp [huniv]
  rw [ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem p2_1 : p2_1_stmt := by
  refine ⟨placeMeasure21_prob, ?_⟩
  change (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3 → Fin 4))).real
    {f : Fin 3 → Fin 4 | ∀ i : Fin 3, f i = f 0} = 1 / 16
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  have hcard : (Finset.univ.filter
      (fun f : Fin 3 → Fin 4 => ∀ i : Fin 3, f i = f 0)).card = 4 := by decide
  have huniv : (Finset.univ : Finset (Fin 3 → Fin 4)).card = 64 := by decide
  rw [hcard, huniv]
  norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p2_1
