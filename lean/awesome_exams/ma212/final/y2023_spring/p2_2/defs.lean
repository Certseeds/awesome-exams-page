module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-2 的给定对象

题面：有两枚硬币，一枚均匀，另一枚有偏（总是正面朝上）。随机选一枚，连续抛掷
两次。若两次均正面朝上，求该硬币为有偏硬币的概率。

随机试验的结果用三元组 `(biased, toss1, toss2) : Bool × Bool × Bool` 表示：
第一坐标 `true` 表示选中了有偏硬币、`false` 表示选中均匀硬币；
第二、三坐标 `true` 表示正面朝上、`false` 表示反面朝上。
`coinWeight22` 为各结果的概率：选中有偏硬币（概率 $1/2$）后总出正面；
选中均匀硬币（概率 $1/2$）后两次独立各以 $1/2$ 出正面，每个结果概率 $1/8$。
`coinMeasure22` 为这些概率对应的有限测度。
-/

/-- 两枚硬币两轮抛掷试验中各结果的概率权重。 -/
noncomputable def coinWeight22 (ω : Bool × Bool × Bool) : ℝ :=
  if ω.1 then
    (if ω.2.1 then (1 : ℝ) else 0) * (if ω.2.2 then (1 : ℝ) else 0) * (1 / 2 : ℝ)
  else
    (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ)

/-- 试验的有限概率测度。 -/
noncomputable def coinMeasure22 : Measure (Bool × Bool × Bool) :=
  ∑ ω : Bool × Bool × Bool, ENNReal.ofReal (coinWeight22 ω) • Measure.dirac ω

/-- 事件：两次均正面朝上。 -/
def eventBothHeads22 : Set (Bool × Bool × Bool) :=
  {ω | ω.2.1 = true ∧ ω.2.2 = true}

/-- 事件：选中含有偏的硬币。 -/
def eventBiased22 : Set (Bool × Bool × Bool) :=
  {ω | ω.1 = true}

end

end awesome_exams.ma212.final.y2023_spring.p2_2
