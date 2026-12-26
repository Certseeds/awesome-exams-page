module

public import awesome_exams.ma127.midterm.y2021_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_3

@[expose] public section

/-!
# MA127 2021 春 期中 选择题 1-3

原题面：曲面 $2x^2+y^2=z^2$ 是
(A) 双叶双曲面；(B) 椭圆锥面；(C) 单叶双曲面；(D) 椭圆抛物面。

答案：**(B) 椭圆锥面**。方程可写为
$2x^2+y^2=z^2$，即 $a=2,b=1,c=1>0$ 的椭圆锥方程
$ax^2+by^2=cz^2$。

形式化约定：
- 谓词 `IsEllipticConeEquation` 见 `defs.lean`，用存在正系数
  $a,b,c$ 使方程等价于 $ax^2+by^2=cz^2$ 刻画椭圆锥面；
- 命题断言 $2x^2+y^2=z^2$ 满足该谓词（正确选项 (B)）。
-/

/-- 第 1-3 题（正确选项 B）：曲面 $2x^2+y^2=z^2$ 是椭圆锥面。 -/
abbrev p1_3_stmt : Prop :=
  IsEllipticConeEquation (fun x y z : ℝ => 2 * x ^ 2 + y ^ 2 = z ^ 2)

end

end awesome_exams.ma127.midterm.y2021_spring.p1_3
