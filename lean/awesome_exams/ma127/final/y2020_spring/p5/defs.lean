module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 5 题的给定对象

原题面：求曲线
$\mathbf r(t)=(12\sin t)\mathbf i-(12\cos t)\mathbf j+5t\mathbf k$
上距点 $(0,-12,0)$ 沿曲线距离为 $26\pi$ 的点。

说明：
- 起点 $(0,-12,0)$ 对应参数 $t=0$；
- 弧长函数由速度向量的模积分得到，
  $|\mathbf r'(t)|=\sqrt{(12\cos t)^2+(12\sin t)^2+5^2}=13$；
- `pointSet5` 是满足弧长条件的曲线上点的集合。
-/

/-- $\mathbb R^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- 曲线 $\mathbf r(t)=(12\sin t,-12\cos t,5t)$。 -/
noncomputable def curve5 (t : ℝ) : P3 :=
  ![12 * Real.sin t, -(12 * Real.cos t), 5 * t]

/-- 曲线速度向量 $\mathbf r'(t)$（逐坐标求导）。 -/
noncomputable def curveVel5 (t : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => curve5 s i) t

/-- 速度大小 $|\mathbf r'(t)|$。 -/
noncomputable def speed5 (t : ℝ) : ℝ :=
  Real.sqrt ((curveVel5 t 0) ^ 2 + (curveVel5 t 1) ^ 2 + (curveVel5 t 2) ^ 2)

/-- 从 $t=0$ 到参数 $t$ 沿曲线的弧长
$\left|\int_0^t|\mathbf r'(s)|\,ds\right|$。 -/
noncomputable def arcLength5 (t : ℝ) : ℝ :=
  |∫ s in (0 : ℝ)..t, speed5 s|

/-- 沿曲线距离起点 $26\pi$ 的点所构成的集合。 -/
noncomputable def pointSet5 : Set P3 :=
  {p : P3 | ∃ t : ℝ, p = curve5 t ∧ arcLength5 t = 26 * Real.pi}

/-- 候选点 $(0,-12,10\pi)$。 -/
noncomputable def pointPlus5 : P3 :=
  ![0, -12, 10 * Real.pi]

/-- 候选点 $(0,-12,-10\pi)$。 -/
noncomputable def pointMinus5 : P3 :=
  ![0, -12, -10 * Real.pi]

end

end awesome_exams.ma127.final.y2020_spring.p5
