module

public import awesome_exams.ma127.midterm.y2018_spring.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p10

@[expose] public section

/-!
# MA127 2018 春 期中 第十题（Taylor 公式）

原题面：用 $f(x,y)=xe^y$ 在原点处的 Taylor 公式，求 $f$ 在原点附近
的二次近似与三次近似。

答案：
$$P_2(x,y)=x+xy,\qquad
  P_3(x,y)=x+xy+\frac12xy^2.$$

答案笔误说明：参考答案三阶项中第三项写作
$3xy^2f_{xy}(0,0)$，应为 $3xy^2f_{xyy}(0,0)$；由于
$f_{xy}(0,0)=f_{xyy}(0,0)=1$，该笔误不影响最终系数 $\frac12xy^2$，
本形式化按正确的 $f_{xyy}(0,0)$ 使用。

形式化约定：
- 偏导函数与 Taylor 多项式均见 `defs.lean`；
- 命题断言二阶、三阶 Taylor 多项式恒等于答案给出的两个多项式。
-/

/-- 第 10 题：$f(x,y)=xe^y$ 在原点处的二次 Taylor 近似为 $x+xy$，
三次 Taylor 近似为 $x+xy+\frac12xy^2$。 -/
abbrev p10_stmt : Prop :=
  (∀ x y : ℝ, quad10 x y = x + x * y) ∧
    (∀ x y : ℝ, cubic10 x y = x + x * y + (1 / 2) * x * y ^ 2)

end

end awesome_exams.ma127.midterm.y2018_spring.p10
