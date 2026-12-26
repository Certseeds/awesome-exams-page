module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-10 的给定对象

题面：设随机变量 $X\sim U(a,b)$（$a>0$），且
$P(0<X<3)=1/4$、$P(X>4)=1/2$（题面 $P(x>4)$ 为笔误），
求 $P(1<X<5)$。

答案：$\frac34$。$X$ 在 $(a,b)$ 上均匀分布，密度为 $1/(b-a)$。
由 $P(X>4)=1/2$ 知 $4$ 为区间中点，即 $a+b=8$；又 $a>0$ 且
$P(0<X<3)=1/4$ 要求 $a<3$，并给出 $(3-a)/(b-a)=1/4$。
联立得 $a=2,\ b=6$。因此
$P(1<X<5)=\frac{\min(5,6)-\max(1,2)}{6-2}=\frac{5-2}{4}=\frac34$。
（注：若参考答案记作 $1$，疑为题干区间笔误；以题面数据算得 $\frac34$。）
-/

/-- $(a,b)$ 上的均匀分布测度（当 $a<b$ 时为概率测度）。 -/
noncomputable def uniformMeasure210 (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Set.Ioo a b)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_10
