module

public import awesome_exams.ma127.midterm.y2019_spring.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p7

@[expose] public section

/-!
# MA127 2019 春 期中 第七题（空间质点运动）

原题面：质点在 $t=0$ 时位于 $(1,0,-2)$，初速度大小 $|v(0)|=3$，
方向指向点 $(2,-1,3)$，并以恒加速度 $\vec i+2\vec j+\vec k$ 运动，
求其在时刻 $t$ 的位置向量 $r(t)$。

答案：
$$\vec r(t)=\left(\frac{t^2}{2}+\frac{\sqrt3}{3}t+1\right)\vec i
 +\left(t^2-\frac{\sqrt3}{3}t\right)\vec j
 +\left(\frac{t^2}{2}+\frac{5\sqrt3}{3}t-2\right)\vec k.$$

推导：$\overrightarrow{PQ}=(1,-1,5)$，初速度方向为
$(1,-1,5)/\sqrt{27}=(1,-1,5)/(3\sqrt3)$，故
$v(0)=\frac{\sqrt3}{3}(1,-1,5)$；积分 $v'=(1,2,1)$ 得
$v(t)=(t+\frac{\sqrt3}{3},\ 2t-\frac{\sqrt3}{3},\
  t+\frac{5\sqrt3}{3})$，再积分并用 $r(0)=(1,0,-2)$
得上式。

形式化约定：
- 候选位置向量 `r7` 见 `defs.lean`；
- 命题断言 `r7` 满足题设初位置、初速度（正比例于 $\overrightarrow{PQ}$
  且欧氏长度 $3$）与恒加速度条件，即二次导数 $(r7')'=(1,2,1)$；
- 方向与初速度条件用 `∃ c > 0` 加比例与长度表述，避免坐标硬编码。
-/

/-- 第 7 题：候选位置向量 `r7` 满足初始位置、初速度方向/大小
与恒加速度条件。 -/
abbrev p7_stmt : Prop :=
  r7 0 = point7 ∧
    (∃ c : ℝ,
      0 < c ∧
        deriv r7 0 = c • dir7 ∧
        norm3 (deriv r7 0) = 3) ∧
    (∀ t : ℝ, deriv (deriv r7) t = acc7)

end

end awesome_exams.ma127.midterm.y2019_spring.p7
