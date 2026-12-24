module

public import awesome_exams.ma212.final.y2022_fall.p2_10.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-10

原题面：设 $X_1,X_2,\cdots,X_n$ 是来自均匀分布总体
$X\sim U[\theta,3\theta+4]$ 的样本，则未知参数 $\theta$ 的矩估计量
$\hat\theta=\underline{\quad\quad\quad}$。

独立计算与答案：总体均值 $E_\theta[X]=( \theta+3\theta+4)/2=2\theta+2$。
令 $\bar X=2\hat\theta+2$，解得
$\hat\theta=\dfrac{\bar X-2}{2}=\dfrac{\bar X}{2}-1$。

形式化约定：命题断言对 $\theta>-2$，总体一阶矩为 $2\theta+2$；
且对任意容量 $n\ge1$ 的样本均值 $\bar X$，矩方程
$\bar X=E_\theta[X]$ 关于 $\theta$ 的解恰为 $\theta=\bar X/2-1$。
-/

/-- 填空题 2-10：矩估计量为 $\hat\theta=\bar X/2-1$。 -/
abbrev p2_10_stmt : Prop :=
  (∀ θ : ℝ, -2 < θ →
      ∫ x : ℝ, x ∂(uniformFamily θ) = 2 * θ + 2) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (X : Fin n → ℝ), ∀ θ : ℝ, -2 < θ →
      (sampleMean n X = ∫ x : ℝ, x ∂(uniformFamily θ) ↔
        θ = sampleMean n X / 2 - 1))

end

end awesome_exams.ma212.final.y2022_fall.p2_10
