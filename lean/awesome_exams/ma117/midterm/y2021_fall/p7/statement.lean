module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p7

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第七大题

求极限（题面注明不准使用洛必达法则）：

- 7-1：题面写作 `(1 - √x)(1 - 3 √x) / (1 - x²)²` 当 `x → 1`。
  【笔误修正】其中 `1 - 3 √x` 系 `\sqrt[3]{x}`（立方根 `∛x`）排版误写为 `3 \sqrt{x}`：
  若按 `3√x` 理解，分子 `(1 - √x)(1 - 3√x)` 在 `x → 1` 时为一阶无穷小（主部 `x - 1`），
  分母 `(1 - x²)²` 为二阶无穷小（主部 `4(x - 1)²`），两侧极限发散至异号无穷，无有限值；
  官方答案 `1/24` 精确对应立方根 `x^(1/3)`（数值/SymPy 已核）。
  Mathlib 中无 `Real.cbrt`，使用实数幂 `x ^ ((1 : ℝ) / 3)`，滤子取
  `nhdsWithin 1 (Set.Ioi 0 \ {1})` 保证底数为正且排除 `x = 1` 处的 `0/0`。
  立方根因子使 `(1 - x^(1/3)) ~ -(x - 1)/3`，分母 `(1 - x²)² ~ 4(x - 1)²`，
  连同 `(1 - √x) ~ -(x - 1)/2` 得极限 `1/24`。
- 7-2：`lim_{x → 0} (tan x - sin x) / sin(x³) = 1/2`，同样取去心滤子 `𝓝[≠] (0 : ℝ)`。
-/

/-- 第 7-1 题：修正立方根笔误后的极限为 `1/24`。 -/
abbrev p7_1_stmt : Prop :=
  Filter.Tendsto (fun x : ℝ => (1 - Real.sqrt x) * (1 - x ^ ((1 : ℝ) / 3)) / (1 - x ^ 2) ^ 2)
    (nhdsWithin (1 : ℝ) (Set.Ioi 0 \ {1})) (𝓝 (1 / 24))

/-- 第 7-2 题：`(tan x - sin x) / sin (x³)` 当 `x → 0` 时的极限为 `1/2`。 -/
abbrev p7_2_stmt : Prop :=
  Filter.Tendsto (fun x : ℝ => (Real.tan x - Real.sin x) / Real.sin (x ^ 3))
    (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2))

end

end awesome_exams.ma117.midterm.y2021_fall.p7
