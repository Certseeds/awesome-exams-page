module

public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_1

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-- 有限样本空间上的均匀概率测度（`Measure.count` 按基数归一化）。 -/
noncomputable def uniformMeasure {α : Type*} [Fintype α] [MeasurableSpace α] :
    Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

/-- 第 2-1 题的两步抽样样本空间：先在甲袋的 6 只球中取一只（`Fin 6`，
前 2 只表示白球），再从转移后的乙袋的 $\omega+4$ 只球中取一只。 -/
abbrev sampleSpace21 (ω : ℕ) : Type := Fin 6 × Fin (ω + 4)

/-- 事件“从乙袋中取出的是白球”：若首次从甲袋取到白球（前 2 只），
乙袋有 $\omega+1$ 只白球；否则乙袋有 $\omega$ 只白球。 -/
def event21 (ω : ℕ) : Set (sampleSpace21 ω) :=
  {p | (p.1.val < 2 ∧ p.2.val < ω + 1) ∨ (¬ p.1.val < 2 ∧ p.2.val < ω)}

end

end awesome_exams.ma212.final.y2020_spring.p2_1
