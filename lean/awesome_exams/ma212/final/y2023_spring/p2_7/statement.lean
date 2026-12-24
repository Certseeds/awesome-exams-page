module

public import awesome_exams.ma212.final.y2023_spring.p2_7.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_7

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-7

原题面：设 $X_1,X_2,\cdots,X_n$ 是来自均匀分布总体 $X\sim U[\theta,1]$ 的
样本，则未知参数 $\theta$ 的最大似然估计
$\hat{\theta}=\underline{\quad\quad\quad}$。

独立计算：设观测值为 $x_1,\dots,x_n$，其中 $x_i\le1$。密度为
$f_\theta(x)=(1-\theta)^{-1}$（$\theta\le x\le1$），否则为 $0$。
似然函数为正时
$$L(\theta)=\prod_{i=1}^n\frac{1}{1-\theta}=(1-\theta)^{-n},
\qquad \theta\le \min_i x_i<1.$$
在可行区间 $\theta\le\min_i x_i$ 上，$(1-\theta)^{-n}$ 关于 $\theta$ 严格递增，
故最大值在 $\theta=\min_i x_i$ 处取得。因此
$$\hat{\theta}_{\mathrm{MLE}}=\min\{X_1,\dots,X_n\}.$$
（形式化中设所有观测值 $\le1$ 且样本最小值 $<1$；若所有观测值均为 $1$，则在
开区间 $\theta<1$ 上似然无最大值，该退化事件概率为 $0$。）
答案：$\min\{X_1,\dots,X_n\}$。
-/

/-- 2-7 题：均匀分布 $U[\theta,1]$ 的未知参数 $\theta$ 的最大似然估计是样本最小值。 -/
abbrev p2_7_stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ),
    (∀ i : ι, x i ≤ 1) → sampleMin27 x < 1 →
    ∀ thetaHat : ℝ, IsMLE27 x thetaHat ↔ thetaHat = sampleMin27 x

end

end awesome_exams.ma212.final.y2023_spring.p2_7
