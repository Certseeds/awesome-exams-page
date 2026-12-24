module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-1 的给定概念

原题面：掷三粒骰子，则出现的三个点数中最小的点数为 $2$ 的概率是
$\underline{\quad\quad\quad}$。

独立计算：三粒骰子的结果共 $6^3=216$ 种等可能情形。
“最小点数至少为 $2$”有 $5^3=125$ 种，“最小点数至少为 $3$”有 $4^3=64$ 种，
故最小点数恰为 $2$ 的情形有 $125-64=61$ 种，概率为
$$\frac{61}{216}.$$

形式化约定：以 `Fin 3 → Fin 6` 表示三粒骰子的结果（0-based），
每个坐标取其 `val + 1`（即 $1,\dots,6$）；均匀分布由
`Measure.uniformOfFinset Finset.univ` 给出。
-/

/-- 掷三粒均匀六面骰子的结果空间上的均匀概率测度。 -/
noncomputable def diceMeasure : Measure (Fin 3 → Fin 6) :=
  Measure.uniformOfFinset Finset.univ

/-- 三个骰子点数（取值为 $1,\dots,6$）中的最小值。 -/
def minDie (r : Fin 3 → Fin 6) : ℕ :=
  min (r 0).val (min (r 1).val (r 2).val) + 1

end

end awesome_exams.ma212.final.y2022_fall.p2_1
