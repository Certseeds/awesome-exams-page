module

public import awesome_exams.ma212.final.y2021_fall.p2_10.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-10

原题面：设 $X_1,X_2,\cdots,X_m$ 为来自二项分布总体 $b(n,p)$ 的样本，
$\bar X$ 和 $S^2$ 分别为样本均值和样本方差。记统计量
$T=\bar X-S^2$，则 $E(T)=$ ______。

独立核算与答案：$E(X_i)=np$，$D(X_i)=np(1-p)$。样本独立同分布且
$S^2$ 为无偏样本方差，故
$E(\bar X)=np$，$E(S^2)=np(1-p)$。从而
$$E(T)=E(\bar X)-E(S^2)=np-np(1-p)=np^2.$$
答案为 $np^2$。
-/

/-- 2-10 题：若样本来自 $b(n,p)$，则 $E(\bar X-S^2)=np^2$。 -/
abbrev p2_10_stmt : Prop :=
  ∀ (n : ℕ) (p : unitInterval) (m : ℕ), 2 ≤ m →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin m → Ω → ℝ),
    iIndepFun X P →
    (∀ i : Fin m, HasLaw (X i) (binomReal n p) P) →
    (∫ ω, (sampleMean X ω - sampleVariance X ω) ∂P =
      (n : ℝ) * (p : ℝ) ^ 2)

end

end awesome_exams.ma212.final.y2021_fall.p2_10
