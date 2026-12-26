module

public import awesome_exams.ma212.midterm.y2022_fall.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-1

原题面：将 3 本书随机放入 4 个抽屉，问三本书在同一个抽屉中的概率。

独立核算与答案：总结果数 $4^3=64$，同一抽屉的结果数为 $4$，
故概率为 $4/64=1/16$。
-/

/-- 填空题 2-1：3 本书在同一抽屉的概率为 $1/16$。 -/
abbrev p2_1_stmt : Prop :=
  IsProbabilityMeasure placeMeasure21 ∧
  placeMeasure21.real {f : Fin 3 → Fin 4 | ∀ i : Fin 3, f i = f 0} = 1 / 16

end

end awesome_exams.ma212.midterm.y2022_fall.p2_1
