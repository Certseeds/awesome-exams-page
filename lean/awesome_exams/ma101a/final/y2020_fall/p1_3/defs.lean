module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

open MeasureTheory Filter Set
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-3 题（判断题）的给定对象

原题面：在 $[a,b]$ 有界的函数在 $[a,b]$ 可积。

该断言为**假**：例如 $[0,1]$ 上的 Dirichlet 函数
$$
D(x)=\begin{cases}1,&x\in\mathbb{Q},\\0,&x\notin\mathbb{Q}\end{cases}
$$
有界但在 $[0,1]$ 上处处不连续，从而不是 Riemann 可积的。

形式化约定（关于“可积”）：
- Mathlib 中没有直接定义紧区间上的 Riemann 可积性；本文件的
  `RiemannIntegrableOn f a b` 采用 **Lebesgue 判别法** 作为与课程中
  Riemann 可积性等价的刻画：在紧区间 $[a,b]$ 上，有界函数 Riemann 可积
  当且仅当它几乎处处连续（关于 Lebesgue 测度）。
- 对本题而言，这一等价刻画足以严格证明原断言不成立：
  Dirichlet 函数在 $[0,1]$ 上处处不连续，而 $[0,1]$ 的正测度非零，
  故不几乎处处连续，从而不是 Riemann 可积的。
- `BoundedOnInterval f s` 定义为存在常数 $M$ 使 $|f(x)|\le M$ 对所有 $x\in s$ 成立。
- `dirichlet x` 在有理点取 $1$，无理点取 $0$（用 `Classical` 判定）。
-/

/-- 函数 $f$ 在集合 $s$ 上（上下）有界：存在常数 $M$ 使 $|f(x)|\le M$。 -/
def BoundedOnInterval (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ s, |f x| ≤ M

/-- 采用 Lebesgue 判别法刻画的区间 Riemann 可积性：有界且几乎处处连续。 -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BoundedOnInterval f (Set.Icc a b) ∧
    (∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ContinuousAt f x)

/-- Dirichlet 函数：有理点处为 $1$，无理点处为 $0$。 -/
noncomputable def dirichlet (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
