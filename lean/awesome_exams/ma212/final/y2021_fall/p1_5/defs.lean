module

public import Mathlib.Probability.Distributions.Gamma

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-5 的给定对象

原题面：$X_1,X_2,\cdots,X_n$ 来自正态总体 $N(0,\sigma^2)$ 的样本，现检验假设
$H_0:\sigma^2=1$；$H_1:\sigma^2\neq 1$，则选用统计量（ ）。
(A) $\frac{\bar x}{s}\sqrt n$；
(B) $(n-1)S^2$；
(C) $\sum_{i=1}^n X_i^2$；
(D) $\sqrt n\bar X$。

独立核算：因总体均值已知为 $0$，在 $H_0$ 下
$X_i\overset{\text{i.i.d.}}{\sim}N(0,1)$，故
$\sum_{i=1}^n X_i^2\sim\chi^2(n)=\Gamma(\frac n2,\frac12)$，
可直接用于检验 $\sigma^2$；而 (A)、(D) 是均值检验统计量，(B) 用到样本中心化
（在已知均值 $0$ 时失去一自由度），标准答案为 (C)。
（注：若采用无偏样本方差 $S^2$，则在 $H_0$ 下 $(n-1)S^2$ 也服从 $\chi^2(n-1)$，
也可作为检验统计量；本题按课程标准取利用已知均值 $0$ 的 $\sum X_i^2$。）
-/

/-- $\chi^2$ 分布 $\chi^2(k)$ 作为 $\Gamma(k/2,1/2)$ 分布（形状 $k/2$、速率 $1/2$）
的测度；Mathlib 以 `gammaMeasure` 显式定义其密度。 -/
noncomputable def chiSquareMeasure (k : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((k : ℝ) / 2) (1 / 2)

end

end awesome_exams.ma212.final.y2021_fall.p1_5
