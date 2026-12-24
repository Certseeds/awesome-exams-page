module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-4 的给定对象

题面：设 $X_1,X_2,\dots$ 为独立同分布的随机变量序列，服从参数为 $\lambda$
的指数分布，$\Phi$ 为标准正态分布函数，则根据独立同分布的中心极限定理有（　）。

`expStat14 lam X n` 是选项 D 中的统计量
$$\frac{\lambda\sum_{k=1}^{n}X_k-n}{\sqrt n}.$$
指数分布使用 Mathlib 的 `ProbabilityTheory.expMeasure lam`（密度为
$\lambda e^{-\lambda x}$，$x>0$）。
-/

/-- 选项 D 中的统计量 $\frac{\lambda\sum_{k=1}^{n}X_k-n}{\sqrt n}$。 -/
noncomputable def expStat14 {Ω : Type*} (lam : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (lam * (∑ k ∈ Finset.range n, X k ω) - (n : ℝ)) / Real.sqrt (n : ℝ)

end

end awesome_exams.ma212.final.y2023_spring.p1_4
