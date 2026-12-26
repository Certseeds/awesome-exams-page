module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 1-5 题

题面：若函数 `y = f(x)` 在 `x = 0` 处有跳跃间断点，则下列极限必存在的是：
(A) `lim_{x→0} f(x²)`；
(B) `lim_{x→0} (f(x))²`；
(C) `lim_{x→0} f(x³)`；
(D) `lim_{x→0} (f(x) - f(-x))`。

正确选项为 (A)。
建模要点：
- 定义谓词 `HasJumpAt0 f` 表示 `f` 在 `0` 的左右极限都存在但不相等（跳跃间断）。
- 断言 (A) 对任意有跳跃间断的 `f` 都成立：`x ≠ 0` 时 `x² > 0`，
  故 `f(x²)` 只取右侧值，极限存在（等于右极限）。
- 断言 (B)、(C)、(D) 不必存在：取反例 `f15 x = if 0 < x then 1 else 0`（在 `0` 跳跃）。
  在去心邻域 `𝓝[≠] 0` 上，`(f15 x)²` 在右侧恒为 `1`、左侧恒为 `0`；
  `f15 (x³)` 同理（`x³ > 0 ↔ x > 0`）；
  `f15 x - f15 (-x)` 在右侧为 `1`、左侧为 `-1`，三者均无极限。
- 命题包含 `HasJumpAt0 f15` 作为反例合法性的前提。
-/

/-- 谓词：函数 `f` 在 `0` 处有跳跃间断（左右极限存在且不相等）。 -/
abbrev HasJumpAt0 (f : ℝ → ℝ) : Prop :=
  ∃ L1 L2 : ℝ,
    Filter.Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 L1) ∧
    Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L2) ∧
    L1 ≠ L2

/-- 第 1-5 题反例：在 `0` 处跳跃的阶跃函数（`x > 0` 时为 `1`，否则为 `0`）。 -/
noncomputable def f15 (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- 第 1-5 题：(A) 必存在，而 (B)、(C)、(D) 不必存在。 -/
abbrev p1_5_stmt : Prop :=
  (∀ f : ℝ → ℝ, HasJumpAt0 f →
    ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => f (x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 L)) ∧
  HasJumpAt0 f15 ∧
  (¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => (f15 x) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 L)) ∧
  (¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => f15 (x ^ 3)) (𝓝[≠] (0 : ℝ)) (𝓝 L)) ∧
  (¬ ∃ L : ℝ,
    Filter.Tendsto (fun x : ℝ => f15 x - f15 (-x)) (𝓝[≠] (0 : ℝ)) (𝓝 L))

end

end awesome_exams.ma117.midterm.y2022_fall.p1_5
