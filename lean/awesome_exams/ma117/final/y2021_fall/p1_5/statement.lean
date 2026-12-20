module

public import awesome_exams.ma117.final.y2021_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-5 题（选择题）

原题面：方程
$$5x-2-\int_0^x\frac{dt}{1+t^8}=0$$
在 $(0,1)$ 内的实根个数是
(A) $0$；(B) $1$；(C) $2$；(D) 大于 $2$。

正确选项：(B) $1$。

命题 `p1_5_stmt` 断言 `f1_5` 在开区间 $(0,1)$ 内恰有唯一零点。
-$f(0)=-2<0$，$f(1)>0$，由连续性有根；
-$f'(x)=5-\frac1{1+x^8}>4>0$ 在 $(0,1)$ 上严格递增，故根唯一。
-/

/-- 第 1-5 题：`f1_5` 在 $(0,1)$ 内有且仅有一个零点（对应选项 (B)）。 -/
abbrev p1_5_stmt : Prop :=
  ∃! x : ℝ, 0 < x ∧ x < 1 ∧ f1_5 x = 0

end

end awesome_exams.ma117.final.y2021_fall.p1_5
