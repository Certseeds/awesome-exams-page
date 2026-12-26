module

public import awesome_exams.ma127.midterm.y2023_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p5

@[expose] public section

/-!
# MA127 2023 春 期中 第五题

原题面：设
$$L_1:\ x=t,\ y=1,\ z=1+t,\qquad
  L_2:\ x=1+2s,\ y=0,\ z=2s.$$
是否存在同时包含两直线的平面？若存在，求其方程；否则说明理由。

答案：**存在**，平面方程为 $x+2y-z=1$。
$L_1$、$L_2$ 的方位向量分别为 $(1,0,1)$、$(2,0,2)$，互相平行，
故两直线共面；在 $L_1$ 上取 $A=(0,1,1)$、在 $L_2$ 上取 $B=(1,0,0)$，
则 $\overrightarrow{AB}=(1,-1,-1)$，法向量
$(1,0,1)\times(1,-1,-1)=(1,2,-1)$，过 $B$ 的平面为
$(x-1)+2y-z=0$，即 $x+2y-z=1$。

形式化约定：
- `L1`,`L2` 见 `defs.lean`；
- 命题断言：$L_1$、$L_2$ 上所有点满足 $x+2y-z=1$；
  且任一非零系数平面 $ax+by+cz+d=0$ 包含两直线时，其系数
  $(a,b,c,d)$ 必为 $(k,2k,-k,-k)$（$k\ne0$）的倍数，
  即包含两直线的平面唯一。
-/

/-- 第 5 题：两直线 $L_1,L_2$ 同在某平面内，且包含它们的平面唯一，
方程为 $x+2y-z=1$。 -/
abbrev p5_stmt : Prop :=
  (∀ t : ℝ, L1 t 0 + 2 * L1 t 1 - L1 t 2 = 1) ∧
    (∀ s : ℝ, L2 s 0 + 2 * L2 s 1 - L2 s 2 = 1) ∧
    (∀ a b c d : ℝ,
      ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      (∀ t : ℝ, a * t + b * 1 + c * (1 + t) + d = 0) →
      (∀ s : ℝ, a * (1 + 2 * s) + b * 0 + c * (2 * s) + d = 0) →
      ∃ k : ℝ, k ≠ 0 ∧ a = k ∧ b = 2 * k ∧ c = -k ∧ d = -k)

end

end awesome_exams.ma127.midterm.y2023_spring.p5
