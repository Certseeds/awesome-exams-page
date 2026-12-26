module

public import awesome_exams.ma203a.final.y2022_fall_a.p5.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p5

@[expose] public section

/-- 第 5-1 题命题：函数项级数 $\sum_{n=1}^{\infty} f_n(x)$ 在 $[0, \pi/2]$ 上不一致收敛。
写成“不存在和函数 $S$ 使部分和序列在其上一致收敛于 $S$”，与级数不一致收敛严格等价
（若部分和一致收敛于某 $S$，则逐点极限唯一给出 $S = \sum' f_n$）。 -/
abbrev p5_1_stmt : Prop :=
  ¬ ∃ S : ℝ → ℝ,
    TendstoUniformlyOn partialSum S Filter.atTop (Set.Icc 0 (Real.pi / 2))

/-- 第 5-2 题命题：对任意 $\delta \in (0, \pi/2)$，函数项级数 $\sum_{n=1}^{\infty} f_n(x)$
在 $[\delta, \pi/2]$ 上一致收敛（即存在某极限函数 $S$，使部分和序列一致收敛于 $S$）。 -/
abbrev p5_2_stmt : Prop :=
  ∀ δ : ℝ, δ ∈ Set.Ioo 0 (Real.pi / 2) →
    ∃ S : ℝ → ℝ,
      TendstoUniformlyOn partialSum S Filter.atTop (Set.Icc δ (Real.pi / 2))

end

end awesome_exams.ma203a.final.y2022_fall_a.p5
