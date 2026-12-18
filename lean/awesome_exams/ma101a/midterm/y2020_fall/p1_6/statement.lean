module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_6

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 1-6 题（判断题）

原题面：若函数 $f$ 在区间 $I$ 上连续且是单射，则 $f$ 在 $I$ 上严格单调。

该断言为**真**：连续单射将区间映为区间且必严格单调（或严格反单调）。
因此本命题按原题面正向形式化为全称断言（**不取否定**）。

形式化约定：
- 函数取 `f : ℝ → ℝ`；
- “$I$ 是区间” 写成 `Convex ℝ I`：实数集的凸子集恰为区间，涵盖空集、单点、
  开区间、闭区间、半开区间以及有界、无界区间；这与题面“区间”相容。
- “$f$ 在 $I$ 上连续” 写成 `ContinuousOn f I`（Mathlib 定义）；
- “$f$ 是单射（在 $I$ 上）” 写成 `Set.InjOn f I`，即对任意 `x, y ∈ I`，
  `f x = f y → x = y`；
- “$f$ 在 $I$ 上严格单调” 写成 `StrictMonoOn f I ∨ StrictAntiOn f I`，其中
  `StrictMonoOn f I` 为 `∀ x ∈ I, ∀ y ∈ I, x < y → f x < f y`，
  `StrictAntiOn f I` 为 `∀ x ∈ I, ∀ y ∈ I, x < y → f y < f x`（Mathlib 定义）。
- 退化情形：当 `I` 为空集或单点时，`Set.InjOn f I` 与
  `StrictMonoOn f I ∨ StrictAntiOn f I` 均空洞成立，故结论仍为真；命题未对
  `I` 的非空性或非退化性添加任何额外前提。
-/

/-- 第 1-6 题（判断题，答案“对”）：对任意区间 $I \subseteq \mathbb{R}$ 与函数
`f : ℝ → ℝ`，若 `f` 在 `I` 上连续且 `f` 限制在 `I` 上单射，则 `f` 在 `I` 上
严格单调（严格递增或严格递减）。 -/
abbrev p1_6_stmt : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ),
    Convex ℝ I →
      ContinuousOn f I →
        Set.InjOn f I →
          StrictMonoOn f I ∨ StrictAntiOn f I

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_6
