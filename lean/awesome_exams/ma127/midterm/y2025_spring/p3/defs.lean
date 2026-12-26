module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p3

@[expose] public section

/-!
# MA127 2025 春 期中 第三题的给定对象

题面：若加速度 $\mathbf a(t)=-3\mathbf k$，初始位移
$\mathbf r(0)=10\mathbf k$，初始速度 $\mathbf v(0)=\mathbf i+\mathbf j$，
求位移函数 $\mathbf r(t)$。

本题无答案文件，结论为主代理演算核定：
积分得 $\mathbf v(t)=(1,1,-3t)$，
$\mathbf r(t)=(t,t,10-\frac32t^2)$。
-/

/-- 第 3 题给定的常加速度向量 $\mathbf a(t)=(0,0,-3)$。 -/
noncomputable def a3 (_t : ℝ) : Fin 3 → ℝ := ![0, 0, -3]

/-- 第 3 题的速度向量 $\mathbf v(t)=(1,1,-3t)$。 -/
noncomputable def v3 (t : ℝ) : Fin 3 → ℝ := ![1, 1, -3 * t]

/-- 第 3 题的位移向量 $\mathbf r(t)=(t,t,10-\tfrac32t^2)$。 -/
noncomputable def r3 (t : ℝ) : Fin 3 → ℝ := ![t, t, 10 - 3 * t ^ 2 / 2]

end

end awesome_exams.ma127.midterm.y2025_spring.p3
