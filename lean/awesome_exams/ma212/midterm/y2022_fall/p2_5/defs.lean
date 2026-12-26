module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-5 的给定对象

原题面：随机变量 $X\sim U(0,b)$，且 $P\{1<X<3\}=\frac13$，
求 $b$。

独立核算与答案：$X$ 在 $(0,b)$ 上均匀分布（$b>0$），密度 $1/b$。
按 $b$ 相对 $1,3$ 的位置分段：
- 若 $b\le1$，则 $(0,b)\cap(1,3)=\varnothing$，概率 $0$，不合；
- 若 $1<b\le3$，则 $P(1<X<3)=(b-1)/b$，令其等于 $1/3$
  得 $3(b-1)=b$，即 $b=3/2$；
- 若 $b>3$，则 $P(1<X<3)=2/b$，令其等于 $1/3$ 得 $b=6$。

故无附加条件时 $b\in\{6,3/2\}$。标准答案通常默认 $b\ge3$
（区间 $(0,b)$ 覆盖 $(1,3)$），此时唯一解为 $b=6$。

建模约定：`uniformMeasure25 b` 为 $(0,b)$ 上密度 $1/b$ 的测度；
命题同时记录完整解集和 $b\ge3$ 下的唯一解。
-/

/-- $(0,b)$ 上密度 $1/b$ 的均匀测度（$b>0$ 时为概率测度）。 -/
noncomputable def uniformMeasure25 (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / b) • volume.restrict (Set.Ioo (0 : ℝ) b)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_5
