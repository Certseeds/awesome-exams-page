module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_1

@[expose] public section

/-!
# MA127 2020 春 期末 3-1 的给定对象

原题面：求与曲面 $x^2-2y^2+z^2=2$ 相切且平行于平面
$x-y+2z=0$ 的平面方程。

形式化口径：令曲面函数 $F(x,y,z)=x^2-2y^2+z^2-2$，其梯度
$\nabla F(p)$ 由各坐标方向的 `deriv` 偏导数定义。
平行于 $x-y+2z=0$ 的平面方程为 $x-y+2z=d$；它与曲面 $F=0$ 相切，
当且仅当存在点 $p$ 同时位于曲面与平面上，且存在非零实数 $\lambda$
使 $\nabla F(p)=\lambda(1,-1,2)$。
-/

/-- 题设曲面函数 $F(x,y,z)=x^2-2y^2+z^2-2$。 -/
def surface3_1 (p : Fin 3 → ℝ) : ℝ :=
  p 0 ^ 2 - 2 * p 1 ^ 2 + p 2 ^ 2 - 2

/-- 曲面函数 `surface3_1` 在点 $p$ 处的梯度向量 $\nabla F(p)$（由偏导数 `deriv` 定义）。 -/
noncomputable def grad3_1 (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![deriv (fun t : ℝ => surface3_1 ![t, p 1, p 2]) (p 0),
    deriv (fun t : ℝ => surface3_1 ![p 0, t, p 2]) (p 1),
    deriv (fun t : ℝ => surface3_1 ![p 0, p 1, t]) (p 2)]

/-- 平面 $x-y+2z=d$ 与曲面 $x^2-2y^2+z^2=2$ 相切。 -/
def IsTangentPlane3_1 (d : ℝ) : Prop :=
  ∃ p : Fin 3 → ℝ, ∃ lam : ℝ,
    surface3_1 p = 0 ∧
    p 0 - p 1 + 2 * p 2 = d ∧
    lam ≠ 0 ∧
    grad3_1 p = lam • ![1, -1, 2]

end

end awesome_exams.ma127.final.y2020_spring.p3_1
