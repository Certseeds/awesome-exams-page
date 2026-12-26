module

public import awesome_exams.ma127.midterm.y2024_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-2

原题面：曲面 $x^2+y^2-z^2=1$ 是
(A) Elliptical Cone；(B) Hyperboloid of two sheets；
(C) Hyperboloid of one sheet；(D) Elliptical paraboloid。

答案：**(C) Hyperboloid of one sheet（单叶双曲面）**。
方程 $x^2+y^2-z^2=1$ 即
$\frac{x^2}{1^2}+\frac{y^2}{1^2}-\frac{z^2}{1^2}=1$，
为 $a=b=c=1$ 的标准单叶双曲面。

形式化约定：
- 谓词 `IsHyperboloidOneSheetEquation` 见 `defs.lean`，用存在正系数
  $a,b,c$ 使方程等价于 $ax^2+by^2-cz^2=1$ 刻画单叶双曲面；
- 命题断言 $x^2+y^2-z^2=1$ 满足该谓词（正确选项 (C)）。
-/

/-- 第 1-2 题（正确选项 C）：曲面 $x^2+y^2-z^2=1$ 是单叶双曲面。 -/
abbrev p1_2_stmt : Prop :=
  IsHyperboloidOneSheetEquation (fun (x y z : ℝ) => x ^ 2 + y ^ 2 - z ^ 2 = 1)

end

end awesome_exams.ma127.midterm.y2024_spring.p1_2
