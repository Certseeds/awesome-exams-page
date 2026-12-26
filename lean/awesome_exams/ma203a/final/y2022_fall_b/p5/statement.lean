module

public import awesome_exams.ma203a.final.y2022_fall_b.p5.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p5

@[expose] public section

/-!
数学依据说明：
- 5-1：每个部分和 `partialSum N` 都在 $[0, \pi/2]$ 上连续。若级数一致收敛于某 $S$，则 $S$ 在 $0$ 处连续且
  $S(0) = 0$；但在 $x > 0$ 处级数为几何级数型实部/虚部求和，和函数
  $S(x) = \dfrac{e^{-x}\sin x}{1 - 2e^{-x}\cos x + e^{-2x}}$ 在 $x \to 0^+$ 时趋于 $+\infty$
  （也可取 $x_N = \pi/(4N)$ 估计尾段下界，说明尾段上确界不随 $N \to \infty$ 一致趋于 $0$），与连续性矛盾。
- 5-2：当 $x \in [\delta, \pi/2]$（$\delta > 0$）时，$|f_n(x)| \le e^{-nx} \le e^{-n\delta}$。
  因为 $0 < e^{-\delta} < 1$，几何级数 $\sum_{n} e^{-n\delta}$ 收敛，由 Weierstrass M 判别法得一致收敛。
-/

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

end awesome_exams.ma203a.final.y2022_fall_b.p5
