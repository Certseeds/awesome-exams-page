module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-2 的给定对象

原题面：在区间 $[0,1]$ 中随机取两个数 $X,Y$，
则 $P(|X-Y|<\frac12)=\underline{\quad\quad\quad}$。

建模约定：
- `uniformUnit` 是 $[0,1]$ 上的均匀分布测度
  `volume.restrict (Set.Icc 0 1)`（其总测度为 $1$）；
- `uniformPair` 用乘积测度 `uniformUnit.prod uniformUnit` 表示 $(X,Y)$
  的联合分布，即 $X,Y$ 独立同分布于 $[0,1]$ 上的均匀分布；
- `probDiffGap` 是 $P(|X-Y|<1/2)$ 的实数值。
-/

/-- $[0,1]$ 上的均匀分布测度。 -/
noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- $(X,Y)$ 的联合分布测度（独立均匀分布之积）。 -/
noncomputable def uniformPair : Measure (ℝ × ℝ) :=
  uniformUnit.prod uniformUnit

/-- $P(|X-Y|<1/2)$ 的实数值。 -/
noncomputable def probDiffGap : ℝ :=
  uniformPair.real {p : ℝ × ℝ | |p.1 - p.2| < 1 / 2}

end

end awesome_exams.ma212.final.y2019_spring.p1_2
