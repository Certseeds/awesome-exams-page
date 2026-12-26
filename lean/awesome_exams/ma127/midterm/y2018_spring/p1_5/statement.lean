module

public import awesome_exams.ma127.midterm.y2018_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_5

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-5

原题面：曲面 $y^2-x^2=z$ 是双曲抛物面。

答案：**对**。$z=y^2-x^2$ 是标准双曲抛物面（马鞍面）：
其二次型 $y^2-x^2$ 对应系数 $a=-1,b=0,c=1$，满足
$ac-b^2=-1<0$，二次型不定，图像在原点为鞍点。

形式化约定：
- 谓词 `IsHyperbolicParaboloidGraph` 见 `defs.lean`，
  用“图像为二次多项式且二次型非退化不定”刻画双曲抛物面；
- 命题断言 $f(x,y)=y^2-x^2$ 的图像满足该谓词。
-/

/-- 第 1-5 题（判断为真）：曲面 $z=y^2-x^2$ 是双曲抛物面。 -/
abbrev p1_5_stmt : Prop :=
  IsHyperbolicParaboloidGraph (fun x y : ℝ => y ^ 2 - x ^ 2)

end

end awesome_exams.ma127.midterm.y2018_spring.p1_5
