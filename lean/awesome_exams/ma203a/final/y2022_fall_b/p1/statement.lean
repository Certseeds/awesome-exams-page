module

public import awesome_exams.ma203a.final.y2022_fall_b.p1.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p1

@[expose] public section

/-- (1) 幂级数 $\sum_{n=1}^{\infty}\sin\frac{n\pi}{2} \cdot x^n$ 的收敛半径为 $1$。 -/
abbrev p1_1_stmt : Prop :=
  convRadius coeff1 = 1

/-- (2) 幂级数 $\sum_{n=1}^{\infty}(e^n+e^{-n}) x^{2n}$ 的收敛半径为 $e^{-1/2}$（满足 $R^2 = e^{-1}$）。 -/
abbrev p1_2_stmt : Prop :=
  convRadius coeff2 = ENNReal.ofReal (Real.exp (-(1 : ℝ) / 2))

/-- (3) 幂级数 $\sum_{n=1}^{\infty}\arctan\frac{1}{4^n} \cdot x^n$ 的收敛半径为 $4$。 -/
abbrev p1_3_stmt : Prop :=
  convRadius coeff3 = 4

end

end awesome_exams.ma203a.final.y2022_fall_b.p1
