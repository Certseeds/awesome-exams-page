module

public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_2

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-2 题的给定对象

题面：设离散型随机变量 $X$ 的期望为 $\frac{11}{18}$，且其频率函数如下，
其中 $a$ 和 $b$ 为常数：

| $x$ | $a$ | $1$ | $b$ |
| :---: | :---: | :---: | :---: |
| $p$ | $b$ | $\frac12$ | $a$ |

(1) 求 $a^2+b^2$ 的值；
(2) 求 $Z=\frac12 X-\frac14$ 的方差 $D(Z)$。

这里用 Dirac 测度的加权和严格表示该离散分布：
$x=a$ 处质量 $b$，$x=1$ 处质量 $\frac12$，$x=b$ 处质量 $a$。
-/

/-- 第 3-2 题中随机变量 $X$ 的频率函数对应的概率测度
$b\,\delta_a+\frac12\,\delta_1+a\,\delta_b$。 -/
noncomputable def law32 (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal b • Measure.dirac a +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
    ENNReal.ofReal a • Measure.dirac b

/-- 上述分布下随机变量 $X$ 的期望 $E(X)$。 -/
noncomputable def mean32 (a b : ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(law32 a b)

/-- 随机变量 $Z=\frac12X-\frac14$ 在 `law32 a b` 下的方差 $D(Z)$。 -/
noncomputable def varZ32 (a b : ℝ) : ℝ :=
  ProbabilityTheory.variance (fun x : ℝ => x / 2 - 1 / 4) (law32 a b)

end

end awesome_exams.ma212.final.y2022_spring.p3_2
