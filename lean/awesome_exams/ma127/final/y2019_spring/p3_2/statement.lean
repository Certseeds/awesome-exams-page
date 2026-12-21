module

public import awesome_exams.ma127.final.y2019_spring.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p3_2

@[expose] public section

/-!
# MA127 2019 春 期末 填空题 3-2

原题面：函数 $f(x,y)=x^2+xy+y^2-y$ 在点 $(-1,2)$ 处增长最快的方向
（单位向量）是 $\underline{\quad\quad\quad}$。

答案：$(0,1)$。

计算：$\nabla f=(2x+y,\ x+2y-1)$，在 $(-1,2)$ 处
$\nabla f(-1,2)=(0,2)$，单位化得 $(0,1)$。

形式化约定：
- 函数 `f3_2` 与“增长最快方向”谓词 `MaxIncreaseDirection` 定义在 `defs.lean`；
- 该谓词要求方向为单位向量，且其方向导数在一切单位向量中最大；
- 命题断言 $(0,1)$ 是所求方向。
-/

/-- 第 3-2 题：$f(x,y)=x^2+xy+y^2-y$ 在 $(-1,2)$ 处增长最快的单位方向为
$(0,1)$。 -/
abbrev p3_2_stmt : Prop :=
  MaxIncreaseDirection f3_2 ((-1 : ℝ), (2 : ℝ)) ((0 : ℝ), (1 : ℝ))

end

end awesome_exams.ma127.final.y2019_spring.p3_2
