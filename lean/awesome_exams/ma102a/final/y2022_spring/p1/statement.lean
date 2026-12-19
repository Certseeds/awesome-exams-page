module

public import awesome_exams.ma102a.final.y2022_spring.p1.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p1

open Filter
open scoped Topology Interval

@[expose] public section

/-!
# MA102a 2022 春 期末 第 1 题（计算题，24 分）

原题面：

- 1-1：设 $z=xy+xf(\frac yx)$，其中 $f$ 为一元可微函数，求
  $\frac{\partial z}{\partial x},\frac{\partial z}{\partial y}$；
- 1-2：设 $u=xy^2e^{xy}$，求 $u$ 于 $(1,1)$ 处沿
  $(\frac1{\sqrt2},\frac1{\sqrt2})$ 的方向导数；
- 1-3：设 $u,v$ 是由方程组
  $\begin{cases}xu-yv=1\\yu+xv=0\end{cases}$ 所确定的 $x,y$ 的可微函数
  （设 $x^2+y^2\ne0$），求
  $\frac{\partial u}{\partial x},\frac{\partial u}{\partial y},
   \frac{\partial v}{\partial x},\frac{\partial v}{\partial y}$；
- 1-4：计算曲线积分 $\int_L e^{\sqrt{x^2+y^2}}\,ds$，其中 $L$ 为圆周
  $x^2+y^2=a^2$ 位于第一象限的部分。

形式化约定：

- 1-1：$x\ne0$，并假定 $f$ 在 $y/x$ 处可微；偏导数用 `HasDerivAt` 表述，
  $f'$ 记为 `deriv f (y / x)`。
- 1-2：方向导数为
  $\left.\frac{d}{dt}\right|_{t=0}u(1+t/\sqrt2,1+t/\sqrt2)$，
  用 `HasDerivAt` 表述其存在性与值 $5\sqrt2\,e/2$。
- 1-3：把 $u,v$ 视为二元可微函数 `u v : ℝ → ℝ → ℝ`，在 $x$ 的邻域内固定 $y$
  满足第一、二方程（`∀ᶠ t in 𝓝 x, implEq1 u v t y` 等），且在 $y$ 的邻域内固定
  $x$ 满足方程，并假定相应的单变量函数在 $x$、$y$ 处可微；用 `HasDerivAt`
  结论给出四个偏导数的值与存在性。
- 1-4：取 $a>0$，`lineIntegral14 a` 在 `defs.lean` 中按第一型曲线积分的
  参数化公式严格定义；结论为 $\frac{\pi}{2}ae^a$。
- `p1_stmt` 为四个小题结论的合取。
-/

/-- 1-1：$z=xy+xf(y/x)$ 的两个偏导数。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x y : ℝ), x ≠ 0 → DifferentiableAt ℝ f (y / x) →
    HasDerivAt (fun t : ℝ => z1 f t y)
      (y + f (y / x) - y / x * deriv f (y / x)) x ∧
    HasDerivAt (fun s : ℝ => z1 f x s)
      (x + deriv f (y / x)) y

/-- 1-2：$u=xy^2e^{xy}$ 在 $(1,1)$ 沿 $(1/\sqrt2,1/\sqrt2)$ 的方向导数。 -/
abbrev p1_2_stmt : Prop :=
  HasDerivAt
    (fun t : ℝ => u12 (1 + t / Real.sqrt 2) (1 + t / Real.sqrt 2))
    ((5 / 2 : ℝ) * Real.sqrt 2 * Real.exp 1) 0

/-- 1-3：方程组确定的隐函数 $u,v$ 的四个偏导数。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (u v : ℝ → ℝ → ℝ) (x y : ℝ), x ^ 2 + y ^ 2 ≠ 0 →
    (∀ᶠ t in 𝓝 x, implEq1 u v t y) →
    (∀ᶠ t in 𝓝 x, implEq2 u v t y) →
    DifferentiableAt ℝ (fun t : ℝ => u t y) x →
    DifferentiableAt ℝ (fun t : ℝ => v t y) x →
    (∀ᶠ s in 𝓝 y, implEq1 u v x s) →
    (∀ᶠ s in 𝓝 y, implEq2 u v x s) →
    DifferentiableAt ℝ (fun s : ℝ => u x s) y →
    DifferentiableAt ℝ (fun s : ℝ => v x s) y →
    HasDerivAt (fun t : ℝ => u t y)
        (-(x * u x y + y * v x y) / (x ^ 2 + y ^ 2)) x ∧
      HasDerivAt (fun s : ℝ => u x s)
        ((x * v x y - y * u x y) / (x ^ 2 + y ^ 2)) y ∧
      HasDerivAt (fun t : ℝ => v t y)
        ((-x * v x y + y * u x y) / (x ^ 2 + y ^ 2)) x ∧
      HasDerivAt (fun s : ℝ => v x s)
        (-(x * u x y + y * v x y) / (x ^ 2 + y ^ 2)) y

/-- 1-4：沿第一象限圆周的第一型曲线积分。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    lineIntegral14 a = Real.pi / 2 * a * Real.exp a

/-- 第 1 题：四个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt

end

end awesome_exams.ma102a.final.y2022_spring.p1
