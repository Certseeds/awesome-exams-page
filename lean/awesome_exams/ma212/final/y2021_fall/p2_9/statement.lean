module

public import awesome_exams.ma212.final.y2021_fall.p2_9.defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_9

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-9

原题面：设随机变量 $X_1,X_2,\cdots,X_n,\cdots$ 相互独立，且 $X_i$ 的密度函数为
$$f(x)=\begin{cases}\frac12 e^{-\frac x2},&x\ge0,\\0,&x<0,\end{cases}$$
则当 $n$ 充分大时，随机变量 $Z_n=\frac1n\sum_{i=1}^n X_i$ 的概率分布近似服从
______（请写出分布类型及其参数）。

独立核算与答案：$X_i$ 服从速率 $\frac12$ 的指数分布，均值为 $2$、方差为 $4$。
由中心极限定理
$$\frac{\sqrt n\,(Z_n-2)}{2}\xrightarrow{d}N(0,1),$$
因此当 $n$ 充分大时 $Z_n=\frac1n\sum_{i=1}^n X_i$ 近似服从
$N(2,\frac4n)$（正态分布，均值 $2$，方差 $4/n$）。

命题 `p2_9_stmt` 断言这一中心极限定理结论：对任意独立同分布的
$\mathrm{Exp}(1/2)$ 实值随机变量序列与任意标准正态变量 $Y$，标准化样本均值
$\frac{\sqrt n}{2}(Z_n-2)$ 依分布收敛到 $Y$。
-/

/-- 2-9 题：$\mathrm{Exp}(1/2)$ 样本均值 $Z_n$ 的中心极限定理
（$Z_n$ 近似 $N(2,4/n)$）。 -/
abbrev p2_9_stmt.{u, v} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ),
    iIndepFun X P →
    (∀ i : ℕ, HasLaw (X i) expRateHalf P) →
    HasLaw Y (gaussianReal 0 1) P' →
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) =>
        ((Real.sqrt (n : ℝ))⁻¹ / 2) *
          (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * 2))
      atTop Y (fun _ : ℕ => P) P'

end

end awesome_exams.ma212.final.y2021_fall.p2_9
