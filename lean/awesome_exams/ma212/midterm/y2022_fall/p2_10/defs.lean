module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-10 的给定对象

原题面：设二维随机变量 $(X,Y)\sim N(1,0;1,1;0)$，
求 $P\{XY-Y<0\}$。

独立核算与答案：记号 $N(\mu_1,\mu_2;\sigma_1^2,\sigma_2^2;\rho)$
表示 $X\sim N(1,1)$、$Y\sim N(0,1)$，相关系数 $\rho=0$，
即 $X,Y$ 独立。于是 $U=X-1\sim N(0,1)$ 与 $Y\sim N(0,1)$ 独立，
且
$$XY-Y=Y(X-1)=YU.$$
由于 $(U,Y)$ 联合分布关于交换坐标对称且对角线无质量，
$$P(YU<0)=P(U>0,Y<0)+P(U<0,Y>0)
=\frac12\cdot\frac12+\frac12\cdot\frac12=\frac12.$$

建模约定：`joint210` 为独立 $X\sim N(1,1)$、$Y\sim N(0,1)$
的乘积测度（`gaussianReal` 的第二参数为方差）。
-/

/-- 独立 $X\sim N(1,1)$、$Y\sim N(0,1)$ 的联合分布测度。 -/
noncomputable def joint210 : Measure (ℝ × ℝ) :=
  (gaussianReal (1 : ℝ) (1 : ℝ≥0)).prod
    (gaussianReal (0 : ℝ) (1 : ℝ≥0))

end

end awesome_exams.ma212.midterm.y2022_fall.p2_10
