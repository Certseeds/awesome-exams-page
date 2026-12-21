module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-4 的给定对象

向量场 $F=2x\,i+2z\,j+2y\,k$ 与由三段曲线组成的闭合路径 $C$。

口径说明：题面中 $C_2$ 记作
$r(t)=i+\frac{\pi}{2}(1-t)k$，其起点为 $(1,0,\frac\pi2)$，与
$C_1$ 的终点 $(0,1,\frac\pi2)$ 不衔接，也不与 $C_3$ 的起点 $(0,1,0)$
衔接，不能构成闭合路径。按题面“closed path”及相邻端点匹配，$C_2$
应为竖直直线段
$$r(t)=j+\frac{\pi}{2}(1-t)k=(0,\ 1,\ \tfrac\pi2(1-t)),\quad 0\le t\le1.$$
修订后：
- $C_1$：从 $(1,0,0)$ 到 $(0,1,\frac\pi2)$；
- $C_2$：从 $(0,1,\frac\pi2)$ 到 $(0,1,0)$；
- $C_3$：从 $(0,1,0)$ 到 $(1,0,0)$。

三段均按参数 $t$ 增加方向行进，构成闭合路径。曲线积分按参数方程
$\int_C F\cdot dr=\int_a^b F(r(t))\cdot r'(t)\,dt$ 求和计算。
（事实上 $\nabla\times F=0$，$F$ 为保守场，故沿任意闭路的环量为 $0$。）
-/

/-- 题设向量场 $F=(2x,2z,2y)$。 -/
def vecField3_4 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * p.1, 2 * p.2.2, 2 * p.2.1)

/-- 曲线 $C_1$：$r(t)=(\cos t,\sin t,t)$，$0\le t\le\frac\pi2$。 -/
noncomputable def curve1_4 (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos t, Real.sin t, t)

/-- 曲线 $C_2$（按闭合路径口径修订）：$r(t)=(0,1,\frac\pi2(1-t))$，$0\le t\le1$。 -/
noncomputable def curve2_4 (t : ℝ) : ℝ × ℝ × ℝ :=
  (0, 1, (Real.pi / 2) * (1 - t))

/-- 曲线 $C_3$：$r(t)=(t,1-t,0)$，$0\le t\le1$。 -/
noncomputable def curve3_4 (t : ℝ) : ℝ × ℝ × ℝ :=
  (t, 1 - t, 0)

/-- 三维向量内积。 -/
def dot3_4 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- 参数曲线按分量求导所得的切向量 $r'(t)$。 -/
noncomputable def derivVec3_4 (r : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun s : ℝ => (r s).1) t,
   deriv (fun s : ℝ => (r s).2.1) t,
   deriv (fun s : ℝ => (r s).2.2) t)

/-- 向量场 $F$ 沿参数曲线段的曲线积分（第二型曲线积分）。 -/
noncomputable def lineIntegral3_4
    (r : ℝ → ℝ × ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, dot3_4 (vecField3_4 (r t)) (derivVec3_4 r t)

end

end awesome_exams.ma127.final.y2020_spring_2.p3_4
