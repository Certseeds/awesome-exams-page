module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-5 的给定对象

原题面：随机变量 $X$ 与 $Y$ 相互独立，且都服从标准正态分布 $N(0,1)$，
则下面结论不正确的是（选项见命题文件）：
(A) $Z_1=X^2+Y^2\sim X^2(2)$（即 $\chi^2(2)$）；
(B) $Z_2=X+Y\sim N(0,2)$；
(C) $Z_3=\dfrac{X}{\sqrt{Z_1/2}}\sim t(2)$；
(D) $Z_4=\dfrac{X^2}{Y^2}\sim F(1,1)$。

建模约定：
- `normalPair` 是 $(X,Y)$ 的联合分布，即两个独立标准正态分布测度的乘积
  `stdNormal.prod stdNormal`；
- 坐标函数 `Z1,Z2,Z3,Z4` 按题面定义在 `ℝ × ℝ` 上；在零测集
  $\{(0,0)\}$ 或 $\{Y=0\}$ 上 Lean 实数除法约定除以 $0$ 得 $0$，不影响
  推前分布；
- $\chi^2(2)$ 分布用 `chiSqMeasure 2` 表示，其中
  `chiSqMeasure ν = gammaMeasure (ν/2) (1/2)`（Gamma 分布形状 $\nu/2$、
  速率 $1/2$，对 $\nu=2$ 即密度 $\frac12e^{-x/2}$，$x>0$）；
- $t(2)$ 分布用显式密度测度 `t2Measure` 定义：
  密度为 $\dfrac{\Gamma(3/2)}{\sqrt{2\pi}\Gamma(1)}
  (1+x^2/2)^{-3/2}=\dfrac{1}{2\sqrt2}(1+x^2/2)^{-3/2}$；
- $F(1,1)$ 分布用显式密度测度 `f11Measure` 定义：
  密度为 $\dfrac{1}{\pi\sqrt{x}(1+x)}$（$x>0$）。
- 命题中 `Measure.map Z normalPair` 是 $Z$ 的推前分布，与 `~` 同义。
-/

/-- 标准正态分布测度 $N(0,1)$。 -/
noncomputable def stdNormal : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

/-- 独立标准正态变量 $(X,Y)$ 的联合分布测度。 -/
noncomputable def normalPair : Measure (ℝ × ℝ) :=
  stdNormal.prod stdNormal

/-- $Z_1=X^2+Y^2$。 -/
noncomputable def Z1 (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- $Z_2=X+Y$。 -/
noncomputable def Z2 (p : ℝ × ℝ) : ℝ := p.1 + p.2

/-- $Z_3=X/\sqrt{Z_1/2}$。 -/
noncomputable def Z3 (p : ℝ × ℝ) : ℝ :=
  p.1 / Real.sqrt (Z1 p / 2)

/-- $Z_4=X^2/Y^2$。 -/
noncomputable def Z4 (p : ℝ × ℝ) : ℝ := p.1 ^ 2 / p.2 ^ 2

/-- 自由度为 `ν` 的 $\chi^2$ 分布测度：`gammaMeasure (ν/2) (1/2)`。 -/
noncomputable def chiSqMeasure (ν : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure (ν / 2) (1 / 2)

/-- $t(2)$ 分布的密度
$\frac{1}{2\sqrt2}(1+x^2/2)^{-3/2}$。 -/
noncomputable def t2PDF (x : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt 2)) * Real.rpow (1 + x ^ 2 / 2) (-(3 / 2 : ℝ))

/-- $t(2)$ 分布测度（由显式密度定义）。 -/
noncomputable def t2Measure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (t2PDF x))

/-- $F(1,1)$ 分布的密度 $\frac{1}{\pi\sqrt{x}(1+x)}$（$x>0$）。 -/
noncomputable def f11PDF (x : ℝ) : ℝ :=
  if 0 < x then 1 / (Real.pi * Real.sqrt x * (1 + x)) else 0

/-- $F(1,1)$ 分布测度（由显式密度定义）。 -/
noncomputable def f11Measure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f11PDF x))

end

end awesome_exams.ma212.final.y2019_spring.p1_5
