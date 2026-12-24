module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_7

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-7 的给定对象

题面：设 $X_1,\dots,X_n$ 是来自均匀分布总体 $X\sim U[\theta,1]$ 的样本，
求未知参数 $\theta$ 的最大似然估计。

`uniformDensity27 theta x` 为 $U[\theta,1]$ 的密度函数
$\frac{1}{1-\theta}\mathbf 1_{\theta\le x\le1}$（$\theta<1$）；
`likelihood27 x theta` 为样本 $x$ 的似然函数；
`sampleMin27 x` 为样本最小值。`IsMLE27 x thetaHat` 表示 $\hat\theta$ 使似然
达到最大。
-/

/-- 均匀分布 $U[\theta,1]$ 的密度函数。 -/
noncomputable def uniformDensity27 (theta x : ℝ) : ℝ :=
  if theta ≤ x ∧ x ≤ 1 then (1 - theta)⁻¹ else 0

/-- 样本 $x$ 关于参数 `theta` 的似然函数。 -/
noncomputable def likelihood27 {ι : Type*} [Fintype ι] (x : ι → ℝ) (theta : ℝ) : ℝ :=
  if theta < 1 then ∏ i : ι, uniformDensity27 theta (x i) else 0

/-- 样本最小值。 -/
noncomputable def sampleMin27 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) : ℝ :=
  (Finset.univ.image x).min' (Finset.univ_nonempty.image x)

/-- 参数 $\hat\theta$ 是样本 $x$ 的最大似然估计。 -/
def IsMLE27 {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (thetaHat : ℝ) : Prop :=
  ∀ theta : ℝ, likelihood27 x theta ≤ likelihood27 x thetaHat

end

end awesome_exams.ma212.final.y2023_spring.p2_7
