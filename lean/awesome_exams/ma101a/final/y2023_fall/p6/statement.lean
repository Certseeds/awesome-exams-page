module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p6

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 6 题（本题满分 10 分）

原题面：设 $f(x)$ 和 $g(x)$ 均在 $x_0$ 的某个邻域内有定义，且 $f'(x_0)$ 和
$g'(x_0)$ 均存在。设 $h(x)=\max\{f(x),g(x)\}$。已知 $h(x)$ 在 $x_0$ 处不可导，
证明：
$$f(x_0)=g(x_0),\quad f'(x_0)\ne g'(x_0).$$

形式化约定：

- $f,g:\mathbb{R}\to\mathbb{R}$ 为全函数（在 $x_0$ 的邻域内有定义的条件自动满足）。
- 在 $x_0$ 处可导并具有导数 $L_f,L_g$ 写作 `HasDerivAt f Lf x0`、
  `HasDerivAt g Lg x0`。
- $h(x)=\max(f(x),g(x))$ 在 $x_0$ 处不可导写作
  `¬ DifferentiableAt ℝ (fun x => max (f x) (g x)) x0`。
- 结论为 `f x0 = g x0 ∧ Lf ≠ Lg`。
-/

/-- 第 6 题命题：若 $f,g$ 在 $x_0$ 可导而 $\max(f,g)$ 在 $x_0$ 不可导，
则 $f(x_0)=g(x_0)$ 且 $f'(x_0)\ne g'(x_0)$。 -/
abbrev p6_stmt : Prop :=
  ∀ (f g : ℝ → ℝ) (x0 Lf Lg : ℝ),
    HasDerivAt f Lf x0 → HasDerivAt g Lg x0 →
    ¬ DifferentiableAt ℝ (fun x : ℝ => max (f x) (g x)) x0 →
    f x0 = g x0 ∧ Lf ≠ Lg

end

end awesome_exams.ma101a.final.y2023_fall.p6
