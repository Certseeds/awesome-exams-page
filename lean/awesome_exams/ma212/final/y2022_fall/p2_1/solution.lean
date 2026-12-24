module

public import awesome_exams.ma212.final.y2022_fall.p2_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false
set_option maxRecDepth 10000

namespace awesome_exams.ma212.final.y2022_fall.p2_1

open MeasureTheory

public section

theorem p2_1 : p2_1_stmt := by
  change (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3 → Fin 6))).real
    {r : Fin 3 → Fin 6 | minDie r = 2} = 61 / 216
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  have hcard : (Finset.univ.filter (fun r : Fin 3 → Fin 6 => minDie r = 2)).card = 61 := by
    decide
  have huniv : (Finset.univ : Finset (Fin 3 → Fin 6)).card = 216 := by
    decide
  rw [hcard, huniv]
  norm_num

end

end awesome_exams.ma212.final.y2022_fall.p2_1
