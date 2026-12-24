module

public import awesome_exams.ma212.final.y2023_spring.p1_4.defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_4

open MeasureTheory ProbabilityTheory Filter

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-4

原题面：设 $X_1,X_2,\cdots,X_n,\cdots$ 为独立同分布的随机变量序列，且服从参数为
$\lambda$ 的指数分布，记 $\Phi(x)$ 为标准正态分布函数，则根据独立同分布的中心极限
定理有（　）。

选项：
A. $\lim_{n\to\infty}P\left\{\frac{\sum_{i=1}^n X_i-n\lambda}{\lambda\sqrt n}\le x\right\}
=\Phi(x)$；
B. $\lim_{n\to\infty}P\left\{\frac{\sum_{i=1}^n X_i-n\lambda}{\sqrt{n\lambda}}\le x\right\}
=\Phi(x)$；
C. $\lim_{n\to\infty}P\left\{\frac{\sum_{i=1}^n X_i-\lambda}{\sqrt{n\lambda}}\le x\right\}
=\Phi(x)$；
D. $\lim_{n\to\infty}P\left\{\frac{\lambda\sum_{i=1}^n X_i-n}{\sqrt n}\le x\right\}
=\Phi(x)$。

独立计算：参数为 $\lambda>0$ 的指数分布（密度 $\lambda e^{-\lambda x}$）有
$E(X_i)=1/\lambda$，$\operatorname{Var}(X_i)=1/\lambda^2$。
故 $\sum_{i=1}^n X_i$ 的均值为 $n/\lambda$，标准差为 $\sqrt n/\lambda$。标准化得
$$\frac{\sum_{i=1}^n X_i-n/\lambda}{\sqrt n/\lambda}
=\frac{\lambda\sum_{i=1}^n X_i-n}{\sqrt n},$$
由独立同分布中心极限定理，此统计量依分布收敛到 $N(0,1)$，其分布函数为 $\Phi$。
故答案为 D。
-/

/-- 1-4 题：对参数 $\lambda>0$ 的独立同分布指数样本，选项 D 的统计量
$\frac{\lambda\sum_{k=1}^n X_k-n}{\sqrt n}$ 依分布收敛到标准正态分布。 -/
abbrev p1_4_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ) (_hlam : 0 < lam) (X : ℕ → Ω → ℝ),
    (∀ i : ℕ, HasLaw (X i) (expMeasure lam) P) →
    iIndepFun X P →
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => expStat14 lam X n ω)
      atTop (id : ℝ → ℝ) (fun _ : ℕ => P) (gaussianReal 0 1)

end

end awesome_exams.ma212.final.y2023_spring.p1_4
