module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 3-4 的给定对象

原题面：场 $\mathbf F=\nabla(xy^2z^3)$ 沿椭圆
$C:\ \mathbf r(t)=(\cos t)\mathbf i+(4\sin t)\mathbf j,\ 0\le t\le2\pi$
的环流量为 $\underline{\quad\quad\quad}$。

形式化口径：
- $\mathbb R^3$ 中的点/向量用 `P3 = Fin 3 → ℝ`；
- 梯度由坐标偏导数 `partialCoord3_4` 定义，`grad3_4 phi3_4` 即
  $\nabla(xy^2z^3)$；
- 曲线速度向量由逐坐标导数定义；
- 环流量为 $\int_0^{2\pi}\mathbf F(\mathbf r(t))\cdot\mathbf r'(t)\,dt$。
-/

/-- $\mathbb R^3$ 中的向量（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 对第 $j$ 个坐标的偏导数在点 $p$ 的值。 -/
noncomputable def partialCoord3_4 (f : P3 → ℝ) (j : Fin 3) (p : P3) : ℝ :=
  deriv (fun s : ℝ => f (Function.update p j s)) (p j)

/-- 函数 $f:\mathbb R^3\to\mathbb R$ 的梯度。 -/
noncomputable def grad3_4 (f : P3 → ℝ) (p : P3) : P3 :=
  fun i => partialCoord3_4 f i p

/-- 势函数 $\varphi(x,y,z)=xy^2z^3$。 -/
def phi3_4 (p : P3) : ℝ :=
  p 0 * (p 1) ^ 2 * (p 2) ^ 3

/-- 题设场 $\mathbf F=\nabla\varphi$。 -/
noncomputable def field3_4 (p : P3) : P3 :=
  grad3_4 phi3_4 p

/-- 椭圆曲线 $\mathbf r(t)=(\cos t,4\sin t,0)$。 -/
noncomputable def curve3_4 (t : ℝ) : P3 :=
  ![Real.cos t, 4 * Real.sin t, 0]

/-- 椭圆曲线的速度向量 $\mathbf r'(t)$。 -/
noncomputable def curveVel3_4 (t : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => curve3_4 s i) t

/-- 第 3-4 题的环流量
$\oint_C\mathbf F\cdot d\mathbf r
=\int_0^{2\pi}\mathbf F(\mathbf r(t))\cdot\mathbf r'(t)\,dt$。 -/
noncomputable def circulation3_4 : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    dot3 (field3_4 (curve3_4 t)) (curveVel3_4 t)

end

end awesome_exams.ma127.final.y2020_spring.p3_4
