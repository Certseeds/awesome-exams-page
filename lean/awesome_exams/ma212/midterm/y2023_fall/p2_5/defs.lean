module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-5 的给定对象

原题面：抛一枚公平硬币 10 次。记 $A$ 为总共恰有 2 次正面的事件，
$B$ 为前 5 次全为反面的事件，则 $P(B\mid A)=\underline{\quad\quad\quad}$。

独立核算与答案：10 次抛掷等可能结果共 $2^{10}$ 种。
$A$ 的结果数为 $\binom{10}{2}=45$；
在 $A$ 中且前 5 次全反面的结果数为在后 5 次中选 2 次正面，
即 $\binom52=10$。故
$$P(B\mid A)=\frac{P(A\cap B)}{P(A)}=\frac{10}{45}=\frac29.$$

建模说明：`coinMeasure25` 为 `Fin 10 → Bool` 上的均匀测度，
`true` 表示正面，`false` 表示反面。
-/

/-- `Fin 10 → Bool` 上的均匀测度（每次抛掷独立等可能取正/反）。 -/
noncomputable def coinMeasure25 : Measure (Fin 10 → Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 10 → Bool))

/-- 事件 $A$：总共恰有 2 次正面。 -/
def eventA25 : Set (Fin 10 → Bool) :=
  {ω : Fin 10 → Bool |
    ((Finset.univ : Finset (Fin 10)).filter
      (fun i : Fin 10 => ω i = true)).card = 2}

/-- 事件 $B$：前 5 次全为反面。 -/
def eventB25 : Set (Fin 10 → Bool) :=
  {ω : Fin 10 → Bool | ∀ i : Fin 10, i.val < 5 → ω i = false}

end

end awesome_exams.ma212.midterm.y2023_fall.p2_5
