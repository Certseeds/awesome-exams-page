module

public import awesome_exams.ma101a.final.y2024_fall.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p4

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 4 题（含参积分求导）

原题面：设 $f(x)$ 在 $\mathbb{R}$ 上连续，
$\displaystyle F(x) = \int_0^x f(x^2 + t)\, dt$，求 $F'(x)$。

形式化约定：

- 题面“$f$ 在 $\mathbb{R}$ 上连续”写成 `Continuous f`。
- $F$ 由 `defs.lean` 中的 `F` 给出。
- 结论编码为 `HasDerivAt (F f) ((2 * x + 1) * f (x ^ 2 + x) - 2 * x * f (x ^ 2)) x`，
  对一切 `x : ℝ` 成立。通过换元 $u=x^2+t$ 得
  $F(x)=\int_{x^2}^{x^2+x} f(u)\,du$，再用变上下限积分求导公式即得该表达式。
-/

/-- 第 4 题：若 $f:\mathbb{R}\to\mathbb{R}$ 连续，则对一切 $x\in\mathbb{R}$，
$$F'(x)=(2x+1)f(x^2+x)-2x f(x^2).$$ -/
abbrev p4_stmt : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → ∀ x : ℝ,
    HasDerivAt (F f) ((2 * x + 1) * f (x ^ 2 + x) - 2 * x * f (x ^ 2)) x

end

end awesome_exams.ma101a.final.y2024_fall.p4
