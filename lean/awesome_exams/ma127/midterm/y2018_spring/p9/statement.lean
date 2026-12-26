module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p9

@[expose] public section

/-!
# MA127 2018 春 期中 第九题（曲面上距原点最近的点）

原题面：求曲面 $z^2=xy+4$ 上距原点最近的点。

答案：最近点为 $(0,0,\pm2)$，最近距离为 $2$（平方距离 $4$）。

推导：约束 $z^2=xy+4$ 下平方距离
$$x^2+y^2+z^2=x^2+xy+y^2+4
  =\Bigl(x+\frac y2\Bigr)^2+\frac34y^2+4\ge4,$$
等号成立当且仅当 $x=0,y=0$，此时 $z^2=4$ 即 $z=\pm2$。
（参考答案的拉格朗日乘子法给出同样结论：驻点 $(0,0,\pm2)$
平方距离 $4$，而 $(\pm2,\mp2,0)$ 平方距离 $8$。）

形式化约定：命题对曲面上任意点断言平方距离 $\ge4$，
且平方距离等于 $4$ 当且仅当该点为 $(0,0,\pm2)$。
-/

/-- 第 9 题：曲面 $z^2=xy+4$ 上任意点到原点的平方距离至少为 $4$，
取等当且仅当该点为 $(0,0,2)$ 或 $(0,0,-2)$。 -/
abbrev p9_stmt : Prop :=
  ∀ x y z : ℝ, z ^ 2 = x * y + 4 →
    4 ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧
      (x ^ 2 + y ^ 2 + z ^ 2 = 4 ↔
        x = 0 ∧ y = 0 ∧ (z = 2 ∨ z = -2))

end

end awesome_exams.ma127.midterm.y2018_spring.p9
