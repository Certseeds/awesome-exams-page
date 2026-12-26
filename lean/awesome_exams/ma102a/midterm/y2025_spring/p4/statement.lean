module

public import awesome_exams.ma102a.midterm.y2025_spring.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p4

@[expose] public section

/-!
# MA102a 2025 春 期中 第四大题：命题陈述

原题面：设 $F(x, y)=y^{2}+x+\sin (x y)$。
试证明 $F(x,y)=0$ 在 $(0,0)$ 附近存在隐函数解 $x=x(y)$，并求 $x^{\prime}(0)$。

命题含义：
存在隐函数 `g : ℝ → ℝ` 与开区间半径 `δ > 0`，使得
- `g 0 = 0`（对应点 $(0,0)$）；
- 在 `(-δ, δ)` 内恒有 `F (g y, y) = 0`（方程成立）；
- `g` 在 `(-δ, δ)` 上可导，且 `HasDerivAt g 0 0`（即 $x'(0)=0$）。

证明路线提示（供参考）：
1. Mathlib 隐函数定理（较自动）：
   - 可用 `Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate` 中的
     `implicitFunctionOfBivariate`
     与 `hasStrictFDerivAt_implicitFunctionOfBivariate`：
     该定理对 `f : E₁ → E₂ → F` 解的是 `f v.1 (ψ v.1) = f u.1 u.2`。
     因此令 `f y x = F (x, y)`（`u = (0, 0)`，`u.1` 为 `y`，`u.2` 为 `x`），
     则第二个偏导 `f₂` 是对 `x` 求导：
     `1 + y * Real.cos (y * x)`（在 `(0,0)` 处为 `1`，可逆）；
     第一个偏导 `f₁` 是对 `y` 求导：
     `2 * y + x * Real.cos (y * x)`（在 `(0,0)` 处为 `0`）。
   - `eventually_apply_implicitFunctionOfBivariate` 给局部方程（缩到 `(-δ, δ)`），
     `hasStrictFDerivAt_implicitFunctionOfBivariate` 给严格可导，
     从而得 `DifferentiableOn` 与 `HasDerivAt ψ 0 0`（导数算得 `0`）。
   - `g 0 = 0` 由 `F (ψ 0, 0) = 0` 直接得到：因 `F (x, 0) = x`，故 `ψ 0 = 0`！
2. 初等路线（单调性 + 介值定理 + 夹逼）：
   - 固定 `|y| < 1/2`，`∂F/∂x = 1 + y cos(xy) ≥ 1/2 > 0`，对 `x` 严格递增；
     在 `x ∈ [-c, c]`（如 `c = 1`）端点异号保证唯一解存在；
   - 由方程 `g y = -y^2 - sin (g y * y)` 及 `|sin u| ≤ |u|`
     得 `|g y| ≤ 2 * y^2`（`|y| ≤ 1/2`），
     夹逼立即给出 `g` 在 `0` 连续且 `HasDerivAt g 0 0`（差商 `g y / y → 0`）。
-/

/-- 第四大题命题：存在隐函数 $x=g(y)$，满足方程、可导，且 $g'(0)=0$。 -/
abbrev p4_stmt : Prop :=
  ∃ (g : ℝ → ℝ) (δ : ℝ),
    0 < δ ∧
      g 0 = 0 ∧
      (∀ y ∈ Set.Ioo (-δ) δ, F (g y, y) = 0) ∧
      DifferentiableOn ℝ g (Set.Ioo (-δ) δ) ∧
      HasDerivAt g 0 0

end

end awesome_exams.ma102a.midterm.y2025_spring.p4
