module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-7 的给定对象

原题面：假设 $X\sim N(\mu,4)$ 为一个正态分布随机变量，已知
$P(X\le1)=0.1587$，求 $\mu$（提示：$\Phi(1)=0.8413$，其中 $\Phi$ 为标准
正态分布函数）。

独立核算与答案：这里 $N(\mu,4)$ 的第二参数为方差 $\sigma^2=4$，故标准差
$\sigma=2$，标准化得
$$P(X\le1)=P\!\left(\frac{X-\mu}{2}\le\frac{1-\mu}{2}\right)
=\Phi\!\left(\frac{1-\mu}{2}\right).$$
标准正态分布关于 $0$ 对称，$\Phi(-1)=1-\Phi(1)$。按题设近似值
$\Phi(1)=0.8413$ 与 $P(X\le1)=0.1587=1-0.8413=\Phi(-1)$，得
$\Phi((1-\mu)/2)=\Phi(-1)$。由 $\Phi$ 严格单调，
$\frac{1-\mu}{2}=-1$，即 $\mu=3$。

数值说明：$0.1587$ 与 $0.8413$ 是四舍五入到四位小数的近似值；真实值
$\Phi(1)\approx0.841344746$，精确使 $P(X\le1)=0.1587$ 的 $\mu$ 约为
$2.99963$。按题面提示值作精确等式推理时，结论为 $\mu=3$；本形式化把
“$\Phi(1)=0.8413$”作为条件前提，按题面给出该结论。

建模约定：`Phi27 z` 是标准正态分布函数；`normal27 μ` 是 $N(\mu,4)$
（`gaussianReal` 第二参数为方差）。
-/

/-- 标准正态分布函数 $\Phi(z)=P(Z\le z)$，$Z\sim N(0,1)$。 -/
noncomputable def Phi27 (z : ℝ) : ℝ :=
  (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Iic z)

/-- 方差为 $4$ 的正态分布测度 $N(\mu,4)$。 -/
noncomputable def normal27 (μ : ℝ) : Measure ℝ :=
  gaussianReal μ (4 : ℝ≥0)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_7
