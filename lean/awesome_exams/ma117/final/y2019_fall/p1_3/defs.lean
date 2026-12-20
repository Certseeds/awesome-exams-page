module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_3

@[expose] public section

/-!
# MA117 2019 秋 期末 第 1(3) 题

题面：若可微函数 $f(x)$ 的图像在开区间 $(a,b)$ 上向上凹（concave up，
即函数为凸函数），则对 $c\in(a,b)$，$f$ 在 $c$ 处取得局部极小值当且仅当
$f'(c)=0$。

记号约定：
- “图像在开区间 $(a,b)$ 上向上凹”按标准微积分含义编码为
  `ConvexOn ℝ (Set.Ioo a b) f`（凸函数，derivative 单调不减）；
- “$f$ 在 $c$ 处取得局部极小值”用 Mathlib 的 `IsLocalMin f c`
  （非严格局部极小：$f(c)\le f(x)$ 在 $c$ 的某邻域内成立）；
- $f$ 在 $(a,b)$ 上可微用 `DifferentiableOn ℝ f (Set.Ioo a b)`；
  $c\in(a,b)$ 使该点导数存在，`deriv f c` 即普通导数 $f'(c)$。

注：在标准的“concave up = 凸”解释下，所给陈述为真：
由 $f'(c)=0$ 及凸性可得 $c$ 为极小点；反之由 Fermat 定理，
内点局部极小且可微推出 $f'(c)=0$。若把 “concave up” 误作
“concave down（凹函数）”则陈述会变成假的，但这不是标准英文术语。
-/

/-- 函数 $f$ 在开区间 $(a,b)$ 上为凸函数（graph concave up）。 -/
def ConcaveUpOnInterval (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioo a b) f

end

end awesome_exams.ma117.final.y2019_fall.p1_3
