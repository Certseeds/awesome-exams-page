module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p8

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 8 题（本题满分 10 分）

原题面：设 $f(x)$ 在 $(-\infty,+\infty)$ 上二阶可导，且
$f(-1)=2,\ f(0)=0,\ f(1)=4$。证明：存在 $\xi\in(-1,1)$，使得
$f''(\xi)=6$。

形式化约定：

- “二阶可导”编码为 `Differentiable ℝ f` 且 `Differentiable ℝ (deriv f)`。
- $f''(\xi)$ 用 `deriv (deriv f) ξ` 表示。
- 结论编码为 `∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv f) ξ = 6`。
- 证明对 $g(x)=f(x)-(3x^2+x)$ 在 $[-1,0]$、$[0,1]$ 上两次使用
  Rolle 定理，再对其导数在两点之间使用 Rolle 定理。
-/

/-- 第 8 题命题：二阶可导且过给定三点的函数，其二阶导数在 $(-1,1)$ 内取到 $6$。 -/
abbrev p8_stmt : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    f (-1) = 2 → f 0 = 0 → f 1 = 4 →
    ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv f) ξ = 6

end

end awesome_exams.ma101a.final.y2023_fall.p8
