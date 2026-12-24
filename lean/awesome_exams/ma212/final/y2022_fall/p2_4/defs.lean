module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-4 的给定概念

原题面：设随机变量 $X$ 的频率函数为
$P\{X=-2\}=\frac12,\ P\{X=1\}=a,\ P\{X=3\}=b$，且 $E[X]=0$，
则 $D[X]=\underline{\quad\quad\quad}$。

独立计算：由概率归一化 $\frac12+a+b=1$ 得 $a+b=\frac12$；
由 $E[X]=0$ 得
$$-2\cdot\frac12+1\cdot a+3\cdot b=0\quad\Longrightarrow\quad a+3b=1.$$
两式相减得 $2b=\frac12$，故 $b=\frac14$，$a=\frac14$。
于是
$$E[X^2]=4\cdot\frac12+1\cdot\frac14+9\cdot\frac14
=2+\frac14+\frac94=\frac92,$$
又 $E[X]=0$，故 $D[X]=E[X^2]-(E[X])^2=\dfrac92$。

形式化约定：离散分布用 Dirac 测度的加权和 `law24 a b` 定义，
方差使用 Mathlib 的 `ProbabilityTheory.variance`。
-/

/-- 2-4 的离散分布：在 $-2,1,3$ 处分别赋质量 $1/2,a,b$。 -/
noncomputable def law24 (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • MeasureTheory.Measure.dirac (-2) +
    ENNReal.ofReal a • MeasureTheory.Measure.dirac (1 : ℝ) +
    ENNReal.ofReal b • MeasureTheory.Measure.dirac (3 : ℝ)

end

end awesome_exams.ma212.final.y2022_fall.p2_4
