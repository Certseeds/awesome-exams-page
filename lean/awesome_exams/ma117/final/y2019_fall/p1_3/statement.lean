module

public import awesome_exams.ma117.final.y2019_fall.p1_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_3

@[expose] public section

/-!
# 第 1(3) 题（判断题，结论为真）

原陈述：若可微函数 $f$ 的图像在开区间 $(a,b)$ 上向上凹（concave up），
则 $f$ 在 $c\in(a,b)$ 处取得局部极小值当且仅当 $f'(c)=0$。

形式化采用 `ConvexOn`（凸函数）表示 concave up，`IsLocalMin` 表示
非严格局部极小；在 $a<c<b$ 且 $f$ 在 $(a,b)$ 上可微的条件下，
$c$ 为局部极小点与 `deriv f c = 0` 等价。
-/

/-- 第 1(3) 题命题：在 $(a,b)$ 上可微且向上的凹（凸）函数，其内点
$c$ 为局部极小点当且仅当 $f'(c)=0$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (a b c : ℝ) (f : ℝ → ℝ),
    a < c → c < b →
    DifferentiableOn ℝ f (Set.Ioo a b) →
    ConcaveUpOnInterval f a b →
    (IsLocalMin f c ↔ deriv f c = 0)

end

end awesome_exams.ma117.final.y2019_fall.p1_3
