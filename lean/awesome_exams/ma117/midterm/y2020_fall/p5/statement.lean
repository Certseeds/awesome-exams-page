module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2020_fall.p5

@[expose] public section

/-!
# 2020 秋 MA117 期中 第五大题

题面：`f(x) = (x³ + x - 2)/(x - x²)`，定义域为 `x ≠ 0` 且 `x ≠ 1`。

代数化简：当 `x ≠ 0` 且 `x ≠ 1` 时，`f5 x = -x - 1 - 2/x`；注意 `x = 1` 处原分式为 `0/0 = 0`，
而 `-x - 1 - 2/x` 在 `x = 1` 处取值 `-4`，因此恒等式只在去心/挖点邻域或 `x ≠ 0, 1` 上成立。
在定义域内 `f5' x = -1 + 2/x²`，`f5'' x = -4/x³`（`deriv` 在不可导点默认取 `0`）。

第 5-3 题为手工绘制函数图像，不形式化为 `Prop`。
-/

/-- 第 5 题公共函数定义：`f5 x = (x³ + x - 2)/(x - x²)`。 -/
noncomputable def f5 (x : ℝ) : ℝ := (x ^ 3 + x - 2) / (x - x ^ 2)

/-- 第 5-1 题：局部极值点与极值精确陈述，且定义域内二阶导数无零点（无拐点）。
定义域外（`x = 0, 1`）不在函数定义域中，不算拐点。 -/
abbrev p5_1_stmt : Prop :=
  (IsLocalMin f5 (-Real.sqrt 2) ∧ f5 (-Real.sqrt 2) = 2 * Real.sqrt 2 - 1) ∧
    (IsLocalMax f5 (Real.sqrt 2) ∧ f5 (Real.sqrt 2) = -2 * Real.sqrt 2 - 1) ∧
    ∀ x : ℝ, x ≠ 0 → x ≠ 1 → deriv (deriv f5) x ≠ 0

/-- 第 5-2 题：垂直渐近线 `x = 0`（左极限 `+∞`，右极限 `-∞`），无水平渐近线，
斜渐近线 `y = -x - 1`（`±∞` 方向均成立，差值 `-2/x → 0` 在极限意义下与 `x = 1` 单点取值无关）。 -/
abbrev p5_2_stmt : Prop :=
  (Tendsto f5 (𝓝[<] (0 : ℝ)) atTop ∧ Tendsto f5 (𝓝[>] (0 : ℝ)) atBot) ∧
    ((¬ ∃ L : ℝ, Tendsto f5 atTop (𝓝 L)) ∧ (¬ ∃ L : ℝ, Tendsto f5 atBot (𝓝 L))) ∧
    (Tendsto (fun x : ℝ => f5 x - (-x - 1)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => f5 x - (-x - 1)) atBot (𝓝 0))

end

end awesome_exams.ma117.midterm.y2020_fall.p5
