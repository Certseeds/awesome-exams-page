module

public import awesome_exams.ma212.final.y2019_spring.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-3

原题面：
(A) 设某种原件的使用寿命 $X$ 的概率密度为
$$f(x;\theta)=\begin{cases}
  2e^{-2(x-\theta)}, & x>\theta,\\
  0, & x\le\theta,
\end{cases}$$
其中 $\theta$ 为未知参数。设 $X_1,X_2,\cdots,X_n$ 是来自总体 $X$
的样本，求参数 $\theta$ 的最大似然估计量。

(B) 设总体 $X$ 的密度函数为
$$f(x;\theta)=\begin{cases}
  \frac{2}{\theta^2}(\theta-x), & 0<x<\theta,\\
  0, & \text{其他},
\end{cases}$$
其中 $\theta>0$ 为未知参数。$X_1,X_2,\cdots,X_n$ 为来自总体 $X$
的样本，求未知参数 $\theta$ 的矩估计量。

独立计算与答案：

**(A) 最大似然估计量：$\hat\theta=X_{(1)}=\min_i X_i$。**

对观测值 $x_1,\dots,x_n$，似然函数（支撑内）为
$$L(\theta)=\prod_{i=1}^n 2e^{-2(x_i-\theta)}
 =2^n e^{-2\sum_i x_i+2n\theta},\qquad
 \theta\le\min_i x_i,$$
当存在 $x_i<\theta$ 时 $L(\theta)=0$。在区间
$(-\infty,\min_i x_i]$ 上，$L(\theta)$ 关于 $\theta$ 严格递增
（因 $2n>0$，导数 $2n L(\theta)>0$），因此唯一最大点为
$\hat\theta=\min_i x_i=X_{(1)}$。

形式化说明：题面在 $x=\theta$ 处规定密度为 $0$。为在通常意义下
取到最大值，`exponentialShiftPDF` 采用非严格条件 $\theta\le x$
（单点改动不影响分布）；若坚持严格 $x>\theta$，似然在
$\theta\to X_{(1)}^-$ 时取上确界，估计量仍为 $X_{(1)}$。
命题 `p3_3_1_stmt` 断言对任意容量 $n\ge1$ 与样本 $x$，
`sampleMin33 n hn x` 是似然函数 `likelihoodA n · x` 的唯一最大点。

**(B) 矩估计量：$\hat\theta=3\bar X$。**

总体一阶原点矩（$\theta>0$）：
$$E_\theta(X)=\int_0^\theta x\cdot\frac{2}{\theta^2}(\theta-x)\,dx
 =\frac{2}{\theta^2}\left[\frac{\theta x^2}{2}-\frac{x^3}{3}\right]_0^\theta
 =\frac{2}{\theta^2}\left(\frac{\theta^3}{2}-\frac{\theta^3}{3}\right)
 =\frac{\theta}{3}.$$
方法（矩）估计令总体一阶矩等于样本一阶矩：
$$\frac{\hat\theta}{3}=\bar X\implies \hat\theta=3\bar X
 =\frac3n\sum_{i=1}^n X_i.$$
（题给密度积分为 $1$：$\int_0^\theta\frac{2}{\theta^2}(\theta-x)dx=1$。）

形式化命题 `p3_3_2_stmt` 断言：
1. 对任意 $\theta>0$，`firstMomentB33 θ = θ/3`；
2. 对任意 $n\ge1$、样本 $x$ 与 $\theta>0$，
   `firstMomentB33 θ = sampleMean33 n x ↔ θ = momentEstimatorB33 n x`，
   即矩估计量唯一为 $3\bar X$。

总命题 `p3_3_stmt` 为 (A)(B) 两个小问结论的合取。
-/

/-- 第 3-3(A) 题：$\theta$ 的最大似然估计量为样本最小值 $X_{(1)}$。 -/
abbrev p3_3_1_stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ),
    IsUniqueMLE (fun θ => likelihoodA n θ x) (sampleMin33 n hn x)

/-- 第 3-3(B) 题：总体一阶矩为 $\theta/3$，故矩估计量唯一为 $3\bar X$。 -/
abbrev p3_3_2_stmt : Prop :=
  (∀ θ : ℝ, 0 < θ → firstMomentB33 θ = θ / 3) ∧
  ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → ℝ), ∀ θ : ℝ, 0 < θ →
    (firstMomentB33 θ = sampleMean33 n x ↔
      θ = momentEstimatorB33 n x)

/-- 第 3-3 题总命题：(A)(B) 两问结论同时成立。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt

end

end awesome_exams.ma212.final.y2019_spring.p3_3
