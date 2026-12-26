module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p1

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第一大题的给定对象

题面：求下面幂级数的收敛半径：
(1) $\sum_{n=1}^{\infty}(-1)^n \ln n \cdot x^n$；
(2) $\sum_{n=1}^{\infty} a^n x^{3n+1}$（$a>0$）；
(3) $\sum_{n=1}^{\infty} \sin\frac{1}{2^n} \cdot x^n$。

建模说明：
- 收敛半径采用经典的无歧义绝对收敛定义：幂级数 $\sum c_n x^n$ 的收敛半径为
  $R = \sup\{r \ge 0 : |x| < r \Rightarrow \sum_n |c_n x^n| \text{ 收敛}\}$（取值于 `ENNReal`），
  与端点处是否条件收敛无关。
- 幂级数指标统一从 $n = 0$ 起，仅在有限项上与原题从 $n=1$ 起的求和不同，不影响收敛半径。
-/

/-- 幂级数 $\sum_{n} c_n x^n$ 的经典收敛半径（绝对收敛半径上确界），取值于 `ENNReal`。 -/
noncomputable def convRadius (c : ℕ → ℝ) : ENNReal :=
  sSup {r : ENNReal | ∀ x : ℝ, ENNReal.ofReal |x| < r → Summable (fun n : ℕ => ‖c n * x ^ n‖)}

/-- (1) 的系数 $c_n = (-1)^n \ln n$（$n=0$ 时 $\ln 0 = 0$，对应常数项为 $0$）。 -/
noncomputable def coeff1 (n : ℕ) : ℝ :=
  (-1) ^ n * Real.log n

/-- (2) 的系数：当 $k = 3n+1$（$n \ge 1$，即 $k \equiv 1 \pmod 3$ 且 $k \ge 4$）时 $c_k = a^n$，
其余为 $0$。与 $\sum_{n=1}^{\infty} a^n x^{3n+1}$ 完全一致。 -/
noncomputable def coeff2 (a : ℝ) (k : ℕ) : ℝ :=
  if k % 3 = 1 ∧ 4 ≤ k then a ^ ((k - 1) / 3) else 0

/-- (3) 的系数 $c_n = \sin(1/2^n)$（$n=0$ 项与题面仅差有限首项，不影响收敛半径）。 -/
noncomputable def coeff3 (n : ℕ) : ℝ :=
  Real.sin (1 / (2 : ℝ) ^ n)

end

end awesome_exams.ma203a.final.y2022_fall_a.p1
