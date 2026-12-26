module

public import awesome_exams.ma212.midterm.y2022_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-5

原题面：设 $X\sim U(0,b)$ 且 $P\{1<X<3\}=1/3$，求 $b$。

独立核算与答案：对 $b>0$，$P(1<X<3)$ 在 $b$ 落在
$(1,3]$ 时为 $(b-1)/b$，在 $b>3$ 时为 $2/b$。
由 $(b-1)/b=1/3$ 得 $b=3/2$；由 $2/b=1/3$ 得 $b=6$。
故完整解为 $b=3/2$ 或 $b=6$；若另加 $b\ge3$，
则唯一解 $b=6$（与标准答案一致）。
-/

/-- 填空题 2-5：对 $b>0$，$P(1<X<3)=1/3$ 当且仅当
$b=6$ 或 $b=3/2$；附加 $b\ge3$ 时当且仅当 $b=6$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ b : ℝ, 0 < b →
    IsProbabilityMeasure (uniformMeasure25 b) ∧
    ((uniformMeasure25 b).real (Set.Ioo (1 : ℝ) 3) = 1 / 3 ↔
      b = 6 ∨ b = 3 / 2) ∧
    ((3 ≤ b ∧ (uniformMeasure25 b).real (Set.Ioo (1 : ℝ) 3) = 1 / 3) ↔
      b = 6)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_5
