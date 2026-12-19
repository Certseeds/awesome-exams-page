module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p8

@[expose] public section

/-!
# MA102a 2022 春 期末 第 8 题的椭圆与最远、最近距离

原题面：平面曲线 $ax^2+2bxy+cy^2=1$（$a,b,c>0$，$ac-b^2>0$）。
-/

/-- 第 8 题的椭圆点集 $\{(x,y):ax^2+2bxy+cy^2=1\}$。 -/
def ellipse8 (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 = 1}

/-- 点 $p=(x,y)$ 到原点的距离 $\sqrt{x^2+y^2}$。 -/
noncomputable def distOrigin8 (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- 椭圆上点到原点的最远距离候选值
$\sqrt{\dfrac{a+c+\sqrt{(a-c)^2+4b^2}}{2(ac-b^2)}}$。 -/
noncomputable def maxDist8 (a b c : ℝ) : ℝ :=
  Real.sqrt
    ((a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / (2 * (a * c - b ^ 2)))

/-- 椭圆上点到原点的最近距离候选值
$\sqrt{\dfrac{a+c-\sqrt{(a-c)^2+4b^2}}{2(ac-b^2)}}$。 -/
noncomputable def minDist8 (a b c : ℝ) : ℝ :=
  Real.sqrt
    ((a + c - Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / (2 * (a * c - b ^ 2)))

end

end awesome_exams.ma102a.final.y2022_spring.p8
