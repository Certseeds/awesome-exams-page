module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-4 的给定对象

原题面：设随机变量 $X\sim N(0,1)$，对于给定的 $\alpha\ (0<\alpha<1)$，
数 $Z_\alpha$ 满足 $P(X>Z_\alpha)=\alpha$。若 $P(|X|<x)=\alpha$，则 $x=$
（选项见命题文件）。

建模约定：
- `stdNormal` 为标准正态分布测度 `gaussianReal 0 1`；
- `probAbsLt x` 精确表示 $P(|X|<x)$；
- `upperTail z` 精确表示 $P(X>z)$；
- 题中的 $Z_\beta$ 由方程 `upperTail z = β` 唯一确定（标准正态分布连续且
  密度处处为正，故上尾概率关于 $z$ 严格递减）。因此不需要额外定义记号
  $Z_\beta$：命题直接断言若 $x$ 满足 $P(|X|<x)=\alpha$、$z$ 满足
  $P(X>z)=(1-\alpha)/2$，则 $x=z$，即 $x=Z_{(1-\alpha)/2}$。
-/

/-- 标准正态分布测度 $N(0,1)$。 -/
noncomputable def stdNormal : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

/-- $P(|X|<x)$ 的实数值，$X\sim N(0,1)$。 -/
noncomputable def probAbsLt (x : ℝ) : ℝ :=
  stdNormal.real {t : ℝ | |t| < x}

/-- 上尾概率 $P(X>z)$ 的实数值，$X\sim N(0,1)$。 -/
noncomputable def upperTail (z : ℝ) : ℝ :=
  stdNormal.real (Set.Ioi z)

end

end awesome_exams.ma212.final.y2019_spring.p1_4
