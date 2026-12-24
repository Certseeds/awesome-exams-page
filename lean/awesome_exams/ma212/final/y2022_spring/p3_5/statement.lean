module

public import awesome_exams.ma212.final.y2022_spring.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-5 题

题面：设总体 $X$ 的频率函数为

| $x$ | 1 | 2 | 3 |
| :---: | :---: | :---: | :---: |
| $p_k$ | $\theta^2$ | $2\theta(1-\theta)$ | $(1-\theta)^2$ |

其中 $\theta(0<\theta<1)$ 为未知参数。已知取得了样本值
$x_1=1,\ x_2=2,\ x_3=1$。
(1) 求 $\theta$ 的最大似然估计值；
(2) 求 $\theta$ 的矩估计值。

独立核算：
(1) 似然函数为
$$
L(\theta)=p_\theta(1)\,p_\theta(2)\,p_\theta(1)
=\theta^2\cdot 2\theta(1-\theta)\cdot\theta^2
=2\theta^5(1-\theta).
$$
对数似然 $\ell(\theta)=5\ln\theta+\ln(1-\theta)+\ln 2$，
求导得 $\ell'(\theta)=\frac5\theta-\frac1{1-\theta}$。
令 $\ell'(\theta)=0$ 得 $5(1-\theta)=\theta$，即 $\theta=\frac56$。
且 $\ell'(\theta)>0$ 当 $\theta<\frac56$、$\ell'(\theta)<0$ 当 $\theta>\frac56$，
故 $\hat\theta_{\mathrm{MLE}}=\frac56$ 是 $(0,1)$ 上唯一最大值点。
(2) 总体均值为
$$
E_\theta(X)=\theta^2+2\cdot 2\theta(1-\theta)+3(1-\theta)^2
=3-2\theta.
$$
样本均值 $\bar x=\frac{1+2+1}{3}=\frac43$。令 $E_\theta(X)=\bar x$，即
$3-2\theta=\frac43$，解得 $\theta=\frac56$。
故矩估计值 $\hat\theta_{\mathrm{MM}}=\frac56$。

答案：(1) $\hat\theta_{\mathrm{MLE}}=\dfrac56$；
(2) $\hat\theta_{\mathrm{MM}}=\dfrac56$。
-/

/-- 3-5(1)：$\theta=5/6$ 是 $(0,1)$ 上似然函数 $L(\theta)$ 的唯一最大值点。 -/
abbrev p3_5_1_stmt : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 →
    likelihood35 θ ≤ likelihood35 (5 / 6) ∧
      (likelihood35 θ = likelihood35 (5 / 6) → θ = 5 / 6)

/-- 3-5(2)：总体均值为 $3-2\theta$，故矩估计方程
$E_\theta(X)=4/3$ 在 $(0,1)$ 上的唯一解为 $\theta=5/6$。 -/
abbrev p3_5_2_stmt : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 →
    mean35 θ = 3 - 2 * θ ∧
      (mean35 θ = 4 / 3 ↔ θ = 5 / 6)

/-- 第 3-5 题：两个小问的合取。 -/
abbrev p3_5_stmt : Prop :=
  p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_5
