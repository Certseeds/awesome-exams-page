module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-3 的给定对象

原题面：在长度为 $a$ 的线段上，于中点两侧各随机取一点，将线段分成三段。
求这三段长度不能构成三角形的概率。

独立核算与答案：把左半段上的点距左端点的距离记为 $U$，右半段上的点距右端点
的距离记为 $V$，则 $U,V$ 独立同分布于 $U(0,a/2)$。三段的长度为
$U$、$V$、$a-U-V$。
其中 $U,V\le a/2$，故三段能构成三角形当且仅当最长边小于 $a/2$，
即 $a-U-V<a/2\iff U+V>a/2$。因此不能构成三角形的事件为
$U+V\le a/2$。

在正方形 $(0,a/2)^2$ 中，区域 $\{u+v\le a/2\}$ 是面积为
$\frac12(a/2)^2$ 的直角三角形，而正方形面积为 $(a/2)^2$，故
$$P(\text{不能构成三角形})=\frac{\frac12(a/2)^2}{(a/2)^2}=\frac12.$$

建模约定：`uniformHalf23 a` 是 $(0,a/2)$ 上密度为 $2/a$ 的均匀概率测度；
`pair23 a` 是其乘积测度，表示 $(U,V)$ 的联合分布。
-/

/-- $(0,a/2)$ 上密度 $2/a$ 的均匀测度（$a>0$ 时为概率测度）。 -/
noncomputable def uniformHalf23 (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 / a) • volume.restrict (Set.Ioo (0 : ℝ) (a / 2))

/-- 两个半区间上独立均匀点的联合测度。 -/
noncomputable def pair23 (a : ℝ) : Measure (ℝ × ℝ) :=
  (uniformHalf23 a).prod (uniformHalf23 a)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_3
