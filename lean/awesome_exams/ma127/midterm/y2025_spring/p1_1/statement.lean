module

public import awesome_exams.ma127.midterm.y2025_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-1

原题面：曲面 $2x^2+y^2=z$ 是
(A) 双叶双曲面；(B) 椭圆锥；(C) 单叶双曲面；(D) 椭圆抛物面。

答案：**(D) 椭圆抛物面**（无答案文件，主代理演算核定）。
$z=2x^2+y^2$ 是二元二次函数 $f(x,y)=2x^2+y^2$ 的图像，
二次型 $2x^2+y^2$ 正定（$a=2,b=0,c=1$，$ac-b^2=2>0$），
故为椭圆抛物面。

形式化约定：
- 谓词 `IsEllipticParaboloidGraph` 见 `defs.lean`；
- 命题断言 $2x^2+y^2$ 满足该谓词（对应选项 D）。
-/

/-- 第 1-1 题（正确选项 D）：曲面 $z=2x^2+y^2$ 是椭圆抛物面。 -/
abbrev p1_1_stmt : Prop :=
  IsEllipticParaboloidGraph (fun x y : ℝ => 2 * x ^ 2 + y ^ 2)

end

end awesome_exams.ma127.midterm.y2025_spring.p1_1
