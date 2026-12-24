module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_2

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-2 的给定对象

原题面：离散型随机变量 $X$ 的频率函数为

| $x$ | $a$ | $1$ | $4$ |
| :---: | :---: | :---: | :---: |
| $p$ | $a$ | $\frac14$ | $b$ |

且已知 $E(X)=\frac32$。
a) 求常数 $a$ 和 $b$ 的值。
b) 设 $Y=2X+1$，求 $Y$ 的方差 $D(Y)$。

独立核算：
由概率和为 $1$ 得 $a+b+\frac14=1$，即 $a+b=\frac34$。
$$E(X)=a\cdot a+1\cdot\frac14+4b=a^2+\frac14+4b=\frac32,$$
代入 $b=\frac34-a$ 得 $a^2-4a+\frac74=0$，即
$(2a-1)(2a-7)=0$，故 $a=\frac12$ 或 $a=\frac72$。由 $b=\frac34-a\ge0$
排除 $a=\frac72$，得
$$a=\frac12,\qquad b=\frac14.$$
又
$$E(X^2)=a\cdot a^2+\frac14\cdot1^2+b\cdot4^2
=\frac12\cdot\frac14+\frac14+\frac14\cdot16=\frac{35}{8},$$
$E(X)=\frac32$，故
$D(X)=\frac{35}{8}-\frac94=\frac{17}{8}$，
$D(Y)=D(2X+1)=4D(X)=\frac{17}{2}$。
-/

/-- 由题表给出的 $\mathbb R$ 上离散分布测度：
在点 $a,1,4$ 处分别有质量 $a,\frac14,b$。 -/
noncomputable def probMeasure32 (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • MeasureTheory.Measure.dirac a +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac 1 +
    ENNReal.ofReal b • MeasureTheory.Measure.dirac 4

end

end awesome_exams.ma212.final.y2021_fall.p3_2
