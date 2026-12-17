module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_4

@[expose] public section

/-- 实向量空间 $V = \mathbb{R}[X]_{\le 2}$：次数不超过 `2` 的实系数多项式构成的
`ℝ`-子空间 `Polynomial.degreeLE ℝ 2`。 -/
noncomputable abbrev V := Polynomial.degreeLE ℝ 2

/-- 有序基 $B = (1, X, X^2)$。由 `Polynomial.degreeLT_succ_eq_degreeLE` 有
`Polynomial.degreeLT ℝ 3 = Polynomial.degreeLE ℝ 2`，故可将
`Polynomial.degreeLT.basis ℝ 3` 经 `LinearEquiv.ofEq` 搬到 `V` 上。
由 `Polynomial.degreeLT.basis_val`（`LinearEquiv.ofEq` 保持底层多项式不变），
`basisB i` 的底层多项式为 `X ^ (i : ℕ)`，即 `basisB 0 = 1`、`basisB 1 = X`、
`basisB 2 = X^2`。 -/
noncomputable def basisB : Module.Basis (Fin 3) ℝ V :=
  (Polynomial.degreeLT.basis ℝ 3).map
    (LinearEquiv.ofEq (Polynomial.degreeLT ℝ 3) (Polynomial.degreeLE ℝ 2)
      (by simpa using (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 2))))

/-- 有序基 $B = (1, X, X^2)$ 的第 `i` 个元素，即 `b i = basisB i`：
`b 0 = 1`，`b 1 = X`，`b 2 = X^2`。 -/
noncomputable def b (i : Fin 3) : V := basisB i

/-- 线性泛函 $f \mapsto f'(i)$：对 $f \in V$ 求形式导数，再在实数 `i` 处求值。 -/
noncomputable def derivEval (i : ℝ) : V →ₗ[ℝ] ℝ :=
  (Polynomial.leval i).comp (Polynomial.derivative.comp V.subtype)

/-- 线性泛函 $g \mapsto g(i)$：在实数 `i` 处求值。 -/
noncomputable def evalAt (i : ℝ) : V →ₗ[ℝ] ℝ :=
  (Polynomial.leval i).comp V.subtype

/-- 双线性型 $\varphi(f, g) = \sum_{i=0}^{2} f'(i)\, g(i)$，其中求和指标 $i = 0, 1, 2$
视为实数，$f'$ 表示 $f$ 的形式导数。 -/
noncomputable def phi : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun f g : V => ∑ i : Fin 3,
      derivEval ((i : ℕ) : ℝ) f * evalAt ((i : ℕ) : ℝ) g)
    (by
      intro f₁ f₂ g
      simp only [map_add, add_mul, Finset.sum_add_distrib])
    (by
      intro c f g
      simp only [map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by
      intro f g₁ g₂
      simp only [map_add, mul_add, Finset.sum_add_distrib])
    (by
      intro c f g
      simp only [map_smul, smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- $\varphi$ 在有序基 $B = (1, X, X^2)$（即 `basisB`）下的 Gram 矩阵，约定
`gram i j = φ (basisB i) (basisB j)`（第 `i` 行第 `j` 列）。 -/
noncomputable def gram : Matrix (Fin 3) (Fin 3) ℝ := fun i j => phi (basisB i) (basisB j)

end

end awesome_exams.ma111.midterm.y2020_spring.p1_4
