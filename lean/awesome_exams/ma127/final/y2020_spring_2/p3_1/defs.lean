module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-1 的给定对象

平面 $3x+\lambda y-3z+16=0$ 与椭球面 $3x^2+y^2+z^2=16$。

平面与曲面在点 $P_0=(x_0,y_0,z_0)$ 相切是指：$P_0$ 在椭球面上且
在平面上，并且两曲面方程在该点由偏导数定义的梯度（法向量）均非零且平行。
-/

/-- 平面 $3x+\lambda y-3z+16=0$ 的左端。 -/
def planeEq3_1 (lam x y z : ℝ) : ℝ :=
  3 * x + lam * y - 3 * z + 16

/-- 椭球面 $3x^2+y^2+z^2=16$ 的方程左端。 -/
def ellipsoidEq3_1 (x y z : ℝ) : ℝ :=
  3 * x ^ 2 + y ^ 2 + z ^ 2 - 16

/-- 三元函数 $f(x,y,z)$ 在点 $(x,y,z)$ 处的偏导梯度
$(\partial_x f,\partial_y f,\partial_z f)$。 -/
noncomputable def grad3_1 (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun t : ℝ => f t y z) x,
   deriv (fun t : ℝ => f x t z) y,
   deriv (fun t : ℝ => f x y t) z)

/-- 平面 $3x+\lambda y-3z+16=0$ 与椭球面 $3x^2+y^2+z^2=16$ 相切：
存在公共点 $P_0=(x_0,y_0,z_0)$，使两方程在该点的梯度均非零且平行。 -/
def IsTangentPlane3_1 (lam : ℝ) : Prop :=
  ∃ x0 y0 z0 : ℝ,
    ellipsoidEq3_1 x0 y0 z0 = 0 ∧
    planeEq3_1 lam x0 y0 z0 = 0 ∧
    let gE := grad3_1 ellipsoidEq3_1 x0 y0 z0
    let gP := grad3_1 (planeEq3_1 lam) x0 y0 z0
    gE ≠ (0, 0, 0) ∧
    gP ≠ (0, 0, 0) ∧
    ∃ c : ℝ, c ≠ 0 ∧
      gE.1 = c * gP.1 ∧ gE.2.1 = c * gP.2.1 ∧ gE.2.2 = c * gP.2.2

end

end awesome_exams.ma127.final.y2020_spring_2.p3_1
