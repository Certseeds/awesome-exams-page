module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p4

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 4 题（含参积分求导）的给定对象

原题面：设 $f(x)$ 在 $\mathbb{R}$ 上连续，
$\displaystyle F(x) = \int_0^x f(x^2 + t)\, dt$，求 $F'(x)$。

这里按题面定义相应的含参积分函数 `F`（对任意 $f$ 与 $x$ 均定义，总函数化）。
注意通过换元 $u=x^2+t$，对任意 $x\in\mathbb{R}$ 有
$$F(x)=\int_{x^2}^{x^2+x} f(u)\,du,$$
因此 $F'(x)=(2x+1)f(x^2+x)-2x f(x^2)$。
-/

/-- 第 4 题中的含参积分函数：对 $f:\mathbb{R}\to\mathbb{R}$ 与 $x:\mathbb{R}$，
$$F(x)=\int_0^x f(x^2+t)\,dt.$$ -/
noncomputable def F (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, f (x ^ 2 + t)

end

end awesome_exams.ma101a.final.y2024_fall.p4
