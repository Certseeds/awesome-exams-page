module

public import awesome_exams.ma203a.final.y2022_fall_a.p1.defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p1

@[expose] public section

/-- (1) 幂级数 $\sum_{n=1}^{\infty}(-1)^n \ln n \cdot x^n$ 的收敛半径为 $1$。 -/
abbrev p1_1_stmt : Prop :=
  convRadius coeff1 = 1

/-- (2) 对 $a > 0$，幂级数 $\sum_{n=1}^{\infty} a^n x^{3n+1}$ 的收敛半径为 $a^{-1/3}$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a : ℝ, 0 < a → convRadius (coeff2 a) = (ENNReal.ofReal a) ^ (-(1 : ℝ) / 3)

/-- (3) 幂级数 $\sum_{n=1}^{\infty} \sin\frac{1}{2^n} \cdot x^n$ 的收敛半径为 $2$。 -/
abbrev p1_3_stmt : Prop :=
  convRadius coeff3 = 2

end

end awesome_exams.ma203a.final.y2022_fall_a.p1
