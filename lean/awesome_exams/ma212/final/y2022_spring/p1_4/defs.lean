module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-4 的给定对象

题面：从总体 $X\sim N(\mu,\sigma^2)$ 中抽取简单随机样本 $X_1,X_2,X_3$，统计量
$$
\begin{array}{ll}
\hat\mu_1=\frac12 x_1+\frac13 x_2+\frac16 x_3, &
\hat\mu_2=\frac12 x_1+\frac14 x_2+\frac14 x_3,\\
\hat\mu_3=\frac13 x_1+\frac13 x_2+\frac13 x_3, &
\hat\mu_4=\frac15 x_1+\frac25 x_2+\frac25 x_3
\end{array}
$$
都是总体均值 $E X=\mu$ 的无偏估计量，则有效的估计量是( )。
（有效指在这四个无偏估计量中方差最小。）

这里把线性估计量抽象为权重向量 `w : Fin 3 → ℝ` 与样本
`X : Fin 3 → Ω → ℝ` 的线性组合 `estimator w X`。
-/

/-- 估计量 $\hat\mu_1$ 的权重向量 $(1/2,1/3,1/6)$。 -/
noncomputable def weight1 : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- 估计量 $\hat\mu_2$ 的权重向量 $(1/2,1/4,1/4)$。 -/
noncomputable def weight2 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- 估计量 $\hat\mu_3$ 的权重向量 $(1/3,1/3,1/3)$。 -/
noncomputable def weight3 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- 估计量 $\hat\mu_4$ 的权重向量 $(1/5,2/5,2/5)$。 -/
noncomputable def weight4 : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]

/-- 以权重 `w` 对三份样本作线性估计得到的估计量
$\sum_{i=1}^3 w_i X_i$。 -/
noncomputable def estimator {Ω : Type*} (w : Fin 3 → ℝ)
    (X : Fin 3 → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i : Fin 3, w i * X i ω

end

end awesome_exams.ma212.final.y2022_spring.p1_4
