module

public import awesome_exams.ma127.midterm.y2025_spring.p2_1.defs
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_1

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-1

原题面：若 $\mathbf v=\langle0,4,-3\rangle$，
$\mathbf u=\langle4,-5,0\rangle$，则
$\operatorname{proj}_{\mathbf v}\mathbf u=\underline{\quad\quad\quad}$。

答案：$\left(0,-\frac{16}5,\frac{12}5\right)$
（无答案文件，主代理演算核定）。
$\mathbf u\cdot\mathbf v=4\cdot0+(-5)\cdot4+0\cdot(-3)=-20$，
$\mathbf v\cdot\mathbf v=0+16+9=25$，故投影
$=\frac{-20}{25}(0,4,-3)=\left(0,-\frac{16}5,\frac{12}5\right)$。

形式化约定：
- `proj21` 见 `defs.lean`；
- 命题断言 `proj21 ![4,-5,0] ![0,4,-3]` 等于上述向量。
-/

/-- 第 2-1 题：$\mathbf u=\langle4,-5,0\rangle$ 在
$\mathbf v=\langle0,4,-3\rangle$ 上的投影为
$(0,-16/5,12/5)$。 -/
abbrev p2_1_stmt : Prop :=
  proj21 ![4, -5, 0] ![0, 4, -3] = ![0, (-16 : ℝ) / 5, 12 / 5]

end

end awesome_exams.ma127.midterm.y2025_spring.p2_1
