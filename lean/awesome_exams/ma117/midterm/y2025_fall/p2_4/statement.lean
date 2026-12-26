module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_4

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 2-4 题（填空）

题面：已知 $f(1) = 8$，$f'(1) = 3$。若 $h(x) = \sqrt[3]{x f(x^2)}$，则 $h'(1) = $ ______。

答案：$7/6$。

建模与核验：
- 实立方根 $h(x) = \sqrt[3]{x f(x^2)}$ 由恒等式 $(h(x))^3 = x f(x^2)$ 刻画
  （实数的三次方根唯一，且 $h(1)^3 = 1 \cdot f(1) = 8$ 给出 $h(1) = 2$）。
- 对恒等式在 $x = 1$ 求导：
  $3 h(1)^2 h'(1) = f(1) + 1 \cdot f'(1) \cdot 2 = 8 + 6 = 14$，
  由 $h(1) = 2$ 得 $12 h'(1) = 14$，即 $h'(1) = 7/6$。
- 建模不引入实幂 `rpow`（Mathlib 中无 `Real.cbrt`），
  直接以恒等式 $(h x)^3 = x f(x^2)$ 与可微性前提刻画隐函数 $h$。
-/

/-- 第 2-4 题：由 `(h x)^3 = x * f (x^2)`、`f 1 = 8`、`f'(1) = 3`、`h 1 = 2` 推出 `h'(1) = 7/6`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (f h : ℝ → ℝ) (hp : ℝ), f 1 = 8 → HasDerivAt f 3 1 → h 1 = 2 →
    HasDerivAt h hp 1 → (∀ x : ℝ, (h x) ^ 3 = x * f (x ^ 2)) → hp = 7 / 6

end

end awesome_exams.ma117.midterm.y2025_fall.p2_4
