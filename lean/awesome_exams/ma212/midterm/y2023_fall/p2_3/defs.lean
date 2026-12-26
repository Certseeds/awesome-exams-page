module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-3 的给定对象

原题面：从 3 个红球、2 个黑球、1 个白球中不放回地任取 2 个球，
则 2 个球均为红球的概率为 $\underline{\quad\quad\quad}$。

独立核算与答案：6 个球中有 3 个红球，不放回取 2 个球共有
$\binom62=15$ 种等可能的无序组合，其中两球均红有
$\binom32=3$ 种，故概率为 $3/15=1/5$。

建模说明：`drawMeasure23` 是 `Fin 6 × Fin 6` 上均匀测度（将取两个球看作
两次有序抽取）。条件于两球不同 `distinctDraw23` 后即为不放回的
等可能有序抽取；红球编号为 $0,1,2$。于是条件概率
$P(\text{bothRed23}\mid\text{distinctDraw23})
=\frac{6}{30}=\frac15$，与无序组合计数一致。
-/

/-- 两次有序抽取空间 `Fin 6 × Fin 6` 上的均匀测度。 -/
noncomputable def drawMeasure23 : Measure (Fin 6 × Fin 6) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 6 × Fin 6))

/-- 两次抽到的球不同（不放回）。 -/
def distinctDraw23 : Set (Fin 6 × Fin 6) :=
  {p : Fin 6 × Fin 6 | p.1 ≠ p.2}

/-- 两次抽到的球均为红球（红球编号为 $0,1,2$）。 -/
def bothRed23 : Set (Fin 6 × Fin 6) :=
  {p : Fin 6 × Fin 6 | p.1.val < 3 ∧ p.2.val < 3}

end

end awesome_exams.ma212.midterm.y2023_fall.p2_3
