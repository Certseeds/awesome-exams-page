module

public import awesome_exams.ma212.midterm.y2023_fall.p2_10.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-10

原题面：设 $X,Y$ 相互独立，分别服从参数为 $1$ 和 $2$ 的指数分布，
$Z=\max(X,Y)$，则对 $z\ge0$，$Z$ 的密度函数为
$\underline{\quad\quad\quad}$。

独立核算与答案：对 $z\ge0$，
$F_Z(z)=(1-e^{-z})(1-e^{-2z})$，求导得
$f_Z(z)=e^{-z}+2e^{-2z}-3e^{-3z}$。
-/

/-- 填空题 2-10：$Z=\max(X,Y)$（$X\sim\mathrm{Exp}(1)$、
$Y\sim\mathrm{Exp}(2)$ 独立）在 $z\ge0$ 上的分布函数为
$(1-e^{-z})(1-e^{-2z})$，密度为 $e^{-z}+2e^{-2z}-3e^{-3z}$。 -/
abbrev p2_10_stmt : Prop :=
  IsProbabilityMeasure pairExp210 ∧
  (∀ z : ℝ, 0 ≤ z →
    cdfZ210 z = (1 - Real.exp (-z)) * (1 - Real.exp (-(2 * z)))) ∧
  (∀ z : ℝ, 0 ≤ z → HasDerivAt cdfZ210 (densityZ210 z) z)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_10
