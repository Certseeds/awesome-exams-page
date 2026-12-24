module

public import awesome_exams.ma212.final.y2022_spring.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-4 题

题面：令 $\{X_1,X_2,\cdots\}$ 是独立同分布的 $N(2,5)$-随机变量序列。
对于正整数 $n$，定义
$$S_n=\sum_{i=1}^n X_i,\qquad \bar X_n=\frac{S_n}{n}.$$
(1) $S_{10},S_{20}$ 与 $\bar X_{20}$ 分别服从何种分布？
(2) $S_{10}$ 与 $S_{20}$ 是否相关？求出 $S_{10}$ 与 $S_{20}$ 的相关系数
$\rho(S_{10},S_{20})$ 来证明你的结论。

独立核算：$X_i$ 独立同分布于 $N(\mu,\sigma^2)$ 且 $\mu=2,\sigma^2=5$。
(1) $n$ 个独立正态之和服从 $N(n\mu,n\sigma^2)$，故
$$
S_{10}\sim N(20,50),\qquad S_{20}\sim N(40,100),\qquad
\bar X_{20}=\frac{S_{20}}{20}\sim N(2,\tfrac14).
$$
(2) 令 $T=X_{11}+\cdots+X_{20}$，则 $S_{20}=S_{10}+T$ 且 $S_{10}$ 与 $T$ 独立。
故
$$
\operatorname{Cov}(S_{10},S_{20})
=\operatorname{Cov}(S_{10},S_{10})+\operatorname{Cov}(S_{10},T)
=50+0=50,
$$
而 $\operatorname{Var}(S_{10})=50$、$\operatorname{Var}(S_{20})=100$，所以
$$
\rho(S_{10},S_{20})
=\frac{50}{\sqrt{50\cdot100}}
=\frac1{\sqrt2}=\frac{\sqrt2}{2}\ne0,
$$
故 $S_{10}$ 与 $S_{20}$ 正相关（相关系数为 $\sqrt2/2$）。

答案：(1) $S_{10}\sim N(20,50)$，$S_{20}\sim N(40,100)$，
$\bar X_{20}\sim N(2,\frac14)$；
(2) $S_{10}$ 与 $S_{20}$ 相关，$\rho(S_{10},S_{20})=\dfrac{\sqrt2}{2}$。
-/

/-- 3-4(1)：$S_{10}\sim N(20,50)$、$S_{20}\sim N(40,100)$、
$\bar X_{20}\sim N(2,1/4)$。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ),
    IsSample34 P X →
    HasLaw (partialSum34 X 10) (gaussianReal 20 50) P ∧
      HasLaw (partialSum34 X 20) (gaussianReal 40 100) P ∧
      HasLaw (fun ω => partialSum34 X 20 ω / 20)
        (gaussianReal 2 ((1 : ℝ≥0) / 4)) P

/-- 3-4(2)：$\operatorname{Cov}(S_{10},S_{20})=50$，相关系数
$\rho(S_{10},S_{20})=\sqrt2/2$（非零，从而相关）。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ),
    IsSample34 P X →
    cov[partialSum34 X 10, partialSum34 X 20; P] = 50 ∧
      corrCoeff34 P (partialSum34 X 10) (partialSum34 X 20) = Real.sqrt 2 / 2

/-- 第 3-4 题：两个小问的合取。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_4
