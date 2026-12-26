module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p7

@[expose] public section

/-!
# MA127 2019 春 期中 第七题（空间质点运动）的给定对象

题面：质点在 $t=0$ 位于 $P=(1,0,-2)$，初速度大小 $|v(0)|=3$，
方向指向 $Q=(2,-1,3)$，加速度恒为 $\vec a=(1,2,1)$。

- 初始速度方向向量 $\overrightarrow{PQ}=(1,-1,5)$；
- 初始速度
  $v(0)=3\frac{\overrightarrow{PQ}}{|\overrightarrow{PQ}|}
   =\frac{\sqrt3}{3}(1,-1,5)$；
- 由 $r'(0)=v(0)$、$r''(t)=(1,2,1)$ 与 $r(0)=P$ 积分得
  $$r(t)=\left(\frac{t^2}{2}+\frac{\sqrt3}{3}t+1,\
    t^2-\frac{\sqrt3}{3}t,\
    \frac{t^2}{2}+\frac{5\sqrt3}{3}t-2\right).$$
这里欧氏长度用 `norm3`（平方和开方），因为 `Fin 3 → ℝ` 的默认
`‖·‖` 是上确界范数而非欧氏范数。
-/

/-- 第 7 题初始位置 $P=(1,0,-2)$。 -/
def point7 : Fin 3 → ℝ :=
  ![1, 0, -2]

/-- 第 7 题目标点 $Q=(2,-1,3)$。 -/
def target7 : Fin 3 → ℝ :=
  ![2, -1, 3]

/-- 初始速度方向向量 $\overrightarrow{PQ}=(1,-1,5)$。 -/
def dir7 : Fin 3 → ℝ :=
  ![1, -1, 5]

/-- 恒加速度向量 $\vec a=(1,2,1)$。 -/
def acc7 : Fin 3 → ℝ :=
  ![1, 2, 1]

/-- $\mathbb R^3$ 向量的欧氏长度
$\sqrt{\sum_i u_i^2}$。 -/
noncomputable def norm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (u i) ^ 2)

/-- 第 7 题所求位置向量
$r(t)=\bigl(\frac{t^2}{2}+\frac{\sqrt3}{3}t+1,\
  t^2-\frac{\sqrt3}{3}t,\
  \frac{t^2}{2}+\frac{5\sqrt3}{3}t-2\bigr)$。 -/
noncomputable def r7 (t : ℝ) : Fin 3 → ℝ :=
  ![t ^ 2 / 2 + (Real.sqrt 3 / 3) * t + 1,
    t ^ 2 - (Real.sqrt 3 / 3) * t,
    t ^ 2 / 2 + (5 * Real.sqrt 3 / 3) * t - 2]

end

end awesome_exams.ma127.midterm.y2019_spring.p7
