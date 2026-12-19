module

public import awesome_exams.ma102a.final.y2022_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p8

@[expose] public section

/-!
# MA102a 2022 春 期末 第 8 题（本题满分 8 分）

原题面：用 Lagrange 乘数法求平面曲线
$ax^2+2bxy+cy^2=1$ 上的点到原点的最远距离和最近距离，
其中 $a,b,c$ 皆为正数，且 $ac-b^2>0$。

形式化约定：

- 曲线点集记为 `ellipse8 a b c`，距离记为 `distOrigin8`。
- 结论中的最远距离与最近距离分别为 `maxDist8 a b c` 与 `minDist8 a b c`，
  即
  $$\sqrt{\frac{a+c+\sqrt{(a-c)^2+4b^2}}{2(ac-b^2)}},
    \qquad
    \sqrt{\frac{a+c-\sqrt{(a-c)^2+4b^2}}{2(ac-b^2)}}.$$
- 命题断言该上界/下界对所有椭圆上的点成立，且都能在椭圆上取到。
-/

/-- 第 8 题命题：椭圆上点到原点的最远、最近距离。 -/
abbrev p8_stmt : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 < a * c - b ^ 2 →
    (∀ p ∈ ellipse8 a b c, distOrigin8 p ≤ maxDist8 a b c) ∧
      (∃ p ∈ ellipse8 a b c, distOrigin8 p = maxDist8 a b c) ∧
      (∀ p ∈ ellipse8 a b c, minDist8 a b c ≤ distOrigin8 p) ∧
      (∃ p ∈ ellipse8 a b c, distOrigin8 p = minDist8 a b c)

end

end awesome_exams.ma102a.final.y2022_spring.p8
