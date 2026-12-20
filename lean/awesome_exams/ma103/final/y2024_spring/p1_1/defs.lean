module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_1

open scoped Matrix

@[expose] public section

/-- 实数方阵 $A$ 以实数 $\mu$ 为特征值：存在非零列向量 $v$ 使 $A v = \mu v$。 -/
def IsEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v

/-- 实数 $m \times m$ 方阵 $A$ 有 $m$ 个互不相同的实特征值，
即存在单射 $e : \mathrm{Fin}\ m \to \mathbb{R}$ 使每个 $e i$ 都是 $A$ 的特征值。 -/
def HasMDistinctEigenvalues {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ e : Fin m → ℝ, Function.Injective e ∧ ∀ i : Fin m, IsEigenvalue A (e i)

end

end awesome_exams.ma103.final.y2024_spring.p1_1
