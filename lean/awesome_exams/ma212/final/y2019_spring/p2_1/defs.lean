module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-1 的给定对象

原题面：设两个独立的随机变量 $X$ 和 $Y$ 服从正态分布 $N(1,1)$，
则 $D(XY)=\underline{\quad\quad\quad}$。

建模约定：
- `normal11` 为 $N(1,1)$ 测度 `gaussianReal 1 1`（均值 $1$，方差 $1$）；
- `normalPair11` 为独立乘积测度 `normal11.prod normal11`，
  即 $(X,Y)$ 的联合分布；
- `productXY p = p.1 * p.2` 表示 $XY$；
- 方差用 `ProbabilityTheory.variance` 严格定义并计算。
-/

/-- $N(1,1)$ 分布测度。 -/
noncomputable def normal11 : Measure ℝ :=
  ProbabilityTheory.gaussianReal 1 1

/-- 独立同分布 $N(1,1)$ 变量 $(X,Y)$ 的联合分布测度。 -/
noncomputable def normalPair11 : Measure (ℝ × ℝ) :=
  normal11.prod normal11

/-- 随机变量 $XY$。 -/
noncomputable def productXY (p : ℝ × ℝ) : ℝ := p.1 * p.2

end

end awesome_exams.ma212.final.y2019_spring.p2_1
