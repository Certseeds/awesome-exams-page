module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p7

@[expose] public section

/-!
# 2024 秋 MA117 期中 第七大题

题面：求 `a ≠ 0`，使曲线 `y = x^2/2` 与 `y^2 + x y = a` 相切，
并求切点处的切线方程。

答案：`a = -27/64`，切点 `(-3/2, 9/8)`，切线 `y = -3/2 x - 9/8`。

建模要点：相切 = 有公共点且两曲线在公共点处切线方向相同。
- 曲线 1 `F(x, y) = y - x^2/2 = 0` 在 `(x0, y0)` 的法向量为 `(-x0, 1)`；
- 曲线 2 `G(x, y) = y^2 + x y - a = 0` 在 `(x0, y0)` 的法向量为 `(y0, x0 + 2 y0)`；
- 两曲线在公共点相切当且仅当法向量平行，即 2×2 行列式为零：
  `(-x0)(x0 + 2 y0) - y0 = 0`。
  用 `TangentCond a x0` 一并刻画公共点 `y0 = x0^2/2`、`y0^2 + x0 y0 = a`
  与上述行列式条件（避免分母 / 乘子 λ 与隐函数求导的额外负担）。
代入 `y0 = x0^2/2` 得 `-x0^2 (x0 + 3/2) = 0`；
`a ≠ 0` 排除 `x0 = 0`（此时 `y0 = 0, a = 0`），
故 `x0 = -3/2`，`y0 = 9/8`，`a = -27/64`。
切线斜率为 `x0 = -3/2`，过 `(-3/2, 9/8)` 的直线为 `y = -3/2 x - 9/8`。
还给出两条纯代数验证：该直线与抛物线之差为 `(1/2)(x + 3/2)^2`
（相切即二重交点），与曲线 2 之差为 `(3/4)(x + 3/2)^2`，均在 `x = -3/2` 取零。
-/

/-- 第 7 题相切条件：`y0 = x0^2/2` 时公共点在 `y^2 + x y = a` 上，
且两曲线法向量 `(-x0, 1)`、`(y0, x0 + 2 y0)` 平行（行列式为零）。 -/
abbrev TangentCond (a x0 : ℝ) : Prop :=
  let y0 : ℝ := x0 ^ 2 / 2
  y0 ^ 2 + x0 * y0 = a ∧ -x0 * (x0 + 2 * y0) - y0 = 0

/-- 第 7 题所得公切线 `y = -3/2 x - 9/8`。 -/
noncomputable def tangentLine7 (x : ℝ) : ℝ :=
  -(3 : ℝ) / 2 * x - 9 / 8

/-- 第七大题：`a = -27/64` 时两曲线在 `(-3/2, 9/8)` 相切，
公切线为 `y = -3/2 x - 9/8`，且 `a ≠ 0` 时 `a` 与切点被唯一确定。 -/
abbrev p7_stmt : Prop :=
  (-27 / 64 : ℝ) ≠ 0 ∧
  TangentCond (-27 / 64) (-3 / 2) ∧
  deriv (fun x : ℝ => x ^ 2 / 2) (-3 / 2) = -(3 : ℝ) / 2 ∧
  tangentLine7 (-3 / 2) = 9 / 8 ∧
  (∀ x : ℝ, x ^ 2 / 2 - tangentLine7 x = (1 / 2 : ℝ) * (x + 3 / 2) ^ 2) ∧
  (∀ x : ℝ,
    (tangentLine7 x) ^ 2 + x * tangentLine7 x - (-27 / 64 : ℝ) =
      (3 / 4 : ℝ) * (x + 3 / 2) ^ 2) ∧
  (∀ a x0 : ℝ, a ≠ 0 → TangentCond a x0 → a = -27 / 64 ∧ x0 = -3 / 2)

end

end awesome_exams.ma117.midterm.y2024_fall.p7
