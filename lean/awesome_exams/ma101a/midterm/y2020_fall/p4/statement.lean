module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p4

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 4 题（证明题：由 $f' = f$ 推出 $f(x) = C e^x$）

原题面：设函数 $f$ 在 $\mathbb{R}$ 上可导，且对任意 $x \in \mathbb{R}$ 有
$f'(x) = f(x)$。证明：存在实常数 $C$，使得 $f(x) = C e^{x}$。

形式化约定：
- 函数取 `f : ℝ → ℝ`；
- “$f$ 在 $\mathbb{R}$ 上可导”写成 `Differentiable ℝ f`，即 `f` 在每一个实数点处可导；
- “对任意 $x \in \mathbb{R}$ 有 $f'(x) = f(x)$”写成 `∀ x : ℝ, deriv f x = f x`，
  其中 `deriv f x` 是 Mathlib 的全局导数，在 `f` 于 `x` 可导时与通常的 $f'(x)$ 一致
  （由 `Differentiable ℝ f` 已知 `f` 处处可导，故这里不会出现“不可导点处 `deriv` 取 `0`”的歧义）；
- “存在实常数 $C$”写成 `∃ C : ℝ`，且 $C$ 与 $x$ 无关：`∃ C : ℝ, ∀ x : ℝ, f x = C * Real.exp x`；
- `Real.exp` 是实指数函数 $x \mapsto e^{x}$；
- 命题不要求 $C$ 的唯一性，也不对 $f$ 添加连续、有界等额外前提。
-/

/-- 第 4 题命题：若 `f : ℝ → ℝ` 在 $\mathbb{R}$ 上处处可导，且对任意实数 `x` 满足
`deriv f x = f x`，则存在实常数 `C`，使得对任意实数 `x` 有
`f x = C * Real.exp x`（即 $f(x) = C e^{x}$）。

量词顺序为：对任意函数 `f`，在 `f` 处处可导且 `f' = f` 的前提下，存在常数 `C`，
使得对任意 `x` 都有 `f x = C * Real.exp x`；`C` 不依赖于 `x`。 -/
abbrev p4_stmt : Prop :=
  ∀ (f : ℝ → ℝ), Differentiable ℝ f → (∀ x : ℝ, deriv f x = f x) →
    ∃ C : ℝ, ∀ x : ℝ, f x = C * Real.exp x

end

end awesome_exams.ma101a.midterm.y2020_fall.p4
