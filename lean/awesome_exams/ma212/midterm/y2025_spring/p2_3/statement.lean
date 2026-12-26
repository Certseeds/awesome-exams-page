module

public import awesome_exams.ma212.midterm.y2025_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-3

原题面：在长度为 $a$ 的线段上，于中点两侧各随机取一点，将线段分成三段。
求这三段长度不能构成三角形的概率。

独立核算与答案：设左侧点到左端点距离为 $U$、右侧点到右端点距离为 $V$，
则 $U,V$ 独立同分布于 $U(0,a/2)$，三段长为 $U,V,a-U-V$。
不能构成三角形等价于最长边至少 $a/2$，即 $a-U-V\ge a/2\iff U+V\le a/2$。
正方形 $(0,a/2)^2$ 中被直线 $u+v=a/2$ 切出的三角形面积占一半，故概率为
$1/2$。
-/

/-- 填空题 2-3：对任意 $a>0$，两个半区间均匀测度及乘积均为概率测度，
且三段不能构成三角形的概率为 $1/2$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    IsProbabilityMeasure (uniformHalf23 a) ∧
      IsProbabilityMeasure (pair23 a) ∧
      (pair23 a).real {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2} = 1 / 2

end

end awesome_exams.ma212.midterm.y2025_spring.p2_3
