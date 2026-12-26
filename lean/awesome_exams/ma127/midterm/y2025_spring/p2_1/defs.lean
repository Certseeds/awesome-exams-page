module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_1

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-1 的给定对象

题面：若 $\mathbf v=\langle0,4,-3\rangle$，
$\mathbf u=\langle4,-5,0\rangle$，求 $\operatorname{proj}_{\mathbf v}\mathbf u$。

本题无答案文件，结论为主代理演算核定：
$\mathbf u\cdot\mathbf v=-20$，$\mathbf v\cdot\mathbf v=25$，
$$\operatorname{proj}_{\mathbf v}\mathbf u
=\frac{\mathbf u\cdot\mathbf v}{\mathbf v\cdot\mathbf v}\mathbf v
=-\frac45\mathbf v=\left(0,-\frac{16}5,\frac{12}5\right).$$

形式化约定：`proj21 u v` 按
$\frac{\sum_i u_iv_i}{\sum_i v_i^2}\,v$ 定义（向量标量乘法 `•`）。
-/

/-- 向量 $\mathbf u$ 在 $\mathbf v$ 上的正交投影
$\dfrac{\mathbf u\cdot\mathbf v}{\mathbf v\cdot\mathbf v}\mathbf v$。 -/
noncomputable def proj21 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((∑ i : Fin 3, u i * v i) / (∑ i : Fin 3, v i * v i)) • v

end

end awesome_exams.ma127.midterm.y2025_spring.p2_1
