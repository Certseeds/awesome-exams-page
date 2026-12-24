module

public import awesome_exams.ma212.final.y2022_fall.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-1

原题面：掷三粒骰子，则出现的三个点数中最小的点数为 $2$ 的概率是
$\underline{\quad\quad\quad}$。

独立计算与答案：总情形数 $6^3=216$；最小点数 $\ge2$ 有 $5^3=125$ 种，
最小点数 $\ge3$ 有 $4^3=64$ 种，故最小点数恰为 $2$ 有 $125-64=61$ 种。
答案为 $\dfrac{61}{216}$。

形式化约定：命题断言均匀测度下事件 $\min=\text{最小值}=2$ 的概率为 $61/216$。
-/

/-- 填空题 2-1：三粒骰子最小点数为 $2$ 的概率为 $61/216$。 -/
abbrev p2_1_stmt : Prop :=
  diceMeasure.real {r : Fin 3 → Fin 6 | minDie r = 2} = 61 / 216

end

end awesome_exams.ma212.final.y2022_fall.p2_1
