module

public import awesome_exams.ma212.final.y2021_fall.p3_1.statement

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

public section

theorem p3_1 : p3_1_stmt := by
  have htot : Fintype.card Placement31 = 64 := by decide
  have h1 : (Finset.univ.filter (fun f : Placement31 => maxLoad31 f = 1)).card = 24 := by
    decide
  have h2 : (Finset.univ.filter (fun f : Placement31 => maxLoad31 f = 2)).card = 36 := by
    decide
  have h3 : (Finset.univ.filter (fun f : Placement31 => maxLoad31 f = 3)).card = 4 := by
    decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [prob31, htot, h1, h2, h3] <;> norm_num

end

end awesome_exams.ma212.final.y2021_fall.p3_1
