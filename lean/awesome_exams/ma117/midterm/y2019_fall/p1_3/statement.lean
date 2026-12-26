module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_3

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 1-3 题

题面：`f` 在 `(-1, 1)` 上可微且 `f (-1) = f 1`，则存在 `|c| < 1` 使 `f' c = 0`。

判断：按字面（未假设 `[-1, 1]` 上连续）为假；
官方回忆版若默认 Rolle 定理前提则为真。
此处忠实形式化字面全称命题的否定（存在反例）：
取 `f x = if x = -1 ∨ x = 1 then 0 else x`，它在 `(-1, 1)` 内等于恒等映射，
满足开区间可微与端点等值，但内部导数恒为 `1 ≠ 0`。
若补充 `ContinuousOn f (Set.Icc (-1 : ℝ) 1)`，则由 Rolle 定理命题为真。
-/

/-- 第 1-3 题字面命题的反例存在性表述（否定原全称结论）。 -/
abbrev p1_3_stmt : Prop :=
  ∃ f : ℝ → ℝ,
    DifferentiableOn ℝ f (Set.Ioo (-1 : ℝ) 1) ∧
      f (-1) = f 1 ∧ ∀ c ∈ Set.Ioo (-1 : ℝ) 1, deriv f c ≠ 0

end

end awesome_exams.ma117.midterm.y2019_fall.p1_3
