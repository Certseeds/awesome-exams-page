module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-4 题的给定对象

题面：令 $\{X_1,X_2,\cdots\}$ 是独立同分布的 $N(2,5)$-随机变量序列。
对于正整数 $n$，定义
$$S_n=\sum_{i=1}^n X_i,\qquad \bar X_n=\frac{S_n}{n}.$$
(1) $S_{10},S_{20}$ 与 $\bar X_{20}$ 分别服从何种分布？
(2) $S_{10}$ 与 $S_{20}$ 是否相关？求出 $S_{10}$ 与 $S_{20}$ 的相关系数
$\rho(S_{10},S_{20})$ 来证明你的结论。

这里用无限序列 $\mathbb N\to\Omega\to\mathbb R$ 表示 $\{X_i\}$，
`partialSum34 X n` 表示前 $n$ 项之和 $S_n$，
`IsSample34` 表示独立同分布于 $N(2,5)$（`gaussianReal 2 5`，方差为 $5$）。
-/

/-- 前 $n$ 项和 $S_n=\sum_{i=0}^{n-1}X_{i+1}$。 -/
noncomputable def partialSum34 {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range n, X i ω

/-- 序列 $X$ 独立同分布于 $N(2,5)$。 -/
def IsSample34 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ i : ℕ, HasLaw (X i) (gaussianReal 2 5) P) ∧ iIndepFun X P

/-- 相关系数
$\rho(X,Y)=\dfrac{\operatorname{Cov}(X,Y)}{\sqrt{\operatorname{Var}(X)\operatorname{Var}(Y)}}$。 -/
noncomputable def corrCoeff34 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  covariance X Y P / Real.sqrt (variance X P * variance Y P)

end

end awesome_exams.ma212.final.y2022_spring.p3_4
