module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p7

@[expose] public section

/-!
# 2025 秋 MA117 期中 第七大题

题面：求常数 $a, b$ 使分段函数
$f(x) = \dfrac{\sin^2(3x)}{x^2 + 4x^3}$（$x > 0$），
$f(x) = a$（$x = 0$），
$f(x) = \dfrac{\sqrt{|1 + 2x|} - 1 - x}{b x^2}$（$x < 0$）
在 $x = 0$ 处连续。

答案：$a = 9$，$b = -1/18$。

建模与核验：
- 右极限：$x \to 0^+$ 时
  $\dfrac{\sin^2(3x)}{x^2(1 + 4x)}
  = \left(\dfrac{\sin 3x}{3x}\right)^2 \cdot \dfrac{9}{1 + 4x} \to 9$。
- 左极限：$x \to 0^-$ 时 $1 + 2x > 0$（充分近 $0$），
  有理化得
  $\dfrac{\sqrt{1 + 2x} - (1 + x)}{b x^2}
  = \dfrac{(1 + 2x) - (1 + x)^2}{b x^2(\sqrt{1 + 2x} + 1 + x)}
  = -\dfrac{1}{b(\sqrt{1 + 2x} + 1 + x)} \to -\dfrac{1}{2b}$（$b \ne 0$）。
  当 $b = 0$ 时按 Lean 约定 `t / 0 = 0`，左侧表达式恒为 $0$，左极限为 $0$；
  此时无论 $a$ 取何值都不可能在 $0$ 连续（右极限为 $9$），与 $b = -1/18$ 的条件一致。
- 连续性要求 $a = 9$ 且 $-\dfrac{1}{2b} = 9$（即 $b = -1/18$）。
-/

/-- 第七大题给定的分段函数 `f7 a b`。 -/
noncomputable def f7 (a b : ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (Real.sin (3 * x)) ^ 2 / (x ^ 2 + 4 * x ^ 3)
  else if x = 0 then a
  else (Real.sqrt |1 + 2 * x| - 1 - x) / (b * x ^ 2)

/-- 第七大题：`f7 a b` 在 `0` 处连续当且仅当 `a = 9` 且 `b = -1/18`。 -/
abbrev p7_stmt : Prop :=
  ∀ a b : ℝ, ContinuousAt (f7 a b) 0 ↔ (a = 9 ∧ b = -1 / 18)

end

end awesome_exams.ma117.midterm.y2025_fall.p7
