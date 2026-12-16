module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p5

open Polynomial

@[expose] public section

/-- 第 5 题中域 $K$ 上次数至多为 $2$ 的多项式构成的 $K$-向量空间
$V = K[X]_{\le 2}$，即 `Polynomial.degreeLE K 2`。 -/
noncomputable abbrev V (K : Type*) [Field K] : Submodule K K[X] :=
  Polynomial.degreeLE K 2

/-- 第 5 题中域 $K$ 上次数至多为 $3$ 的多项式构成的 $K$-向量空间
$W = K[X]_{\le 3}$，即 `Polynomial.degreeLE K 3`。 -/
noncomputable abbrev W (K : Type*) [Field K] : Submodule K K[X] :=
  Polynomial.degreeLE K 3

/-- 第 5 题给定的 $V$ 的有序基 $B = (1, X, X^2)$，按 $1, X, X^2$ 的顺序排列；
第 $j$ 个位置（$j = 0, 1, 2$）依次对应 $1, X, X^2$。 -/
noncomputable def basisB (K : Type*) [Field K] : Fin 3 → V K :=
  ![⟨1, by simp [V, Polynomial.mem_degreeLE]⟩,
    ⟨X, by simp [V, Polynomial.mem_degreeLE]⟩,
    ⟨X ^ 2, by simp [V, Polynomial.mem_degreeLE]⟩]

/-- 第 5 题给定的 $W$ 的有序基 $C = (1, X, X^2, X^3)$，按 $1, X, X^2, X^3$
的顺序排列；第 $j$ 个位置（$j = 0, 1, 2, 3$）依次对应 $1, X, X^2, X^3$。 -/
noncomputable def basisC (K : Type*) [Field K] : Fin 4 → W K :=
  ![⟨1, by simp [W, Polynomial.mem_degreeLE]⟩,
    ⟨X, by simp [W, Polynomial.mem_degreeLE]⟩,
    ⟨X ^ 2, by simp [W, Polynomial.mem_degreeLE]; norm_num⟩,
    ⟨X ^ 3, by simp [W, Polynomial.mem_degreeLE]⟩]

/-- 第 5(iv) 题给定的 $W$ 的另一组有序基 $D = (X^3, X^2, X, 1)$，
按 $X^3, X^2, X, 1$ 的顺序排列（恰与 $C$ 的顺序相反）；
第 $j$ 个位置（$j = 0, 1, 2, 3$）依次对应 $X^3, X^2, X, 1$。 -/
noncomputable def basisD (K : Type*) [Field K] : Fin 4 → W K :=
  ![⟨X ^ 3, by simp [W, Polynomial.mem_degreeLE]⟩,
    ⟨X ^ 2, by simp [W, Polynomial.mem_degreeLE]; norm_num⟩,
    ⟨X, by simp [W, Polynomial.mem_degreeLE]⟩,
    ⟨1, by simp [W, Polynomial.mem_degreeLE]⟩]

/-- 第 5 题给定的线性变换 $T : V \to W$，$f(X) \mapsto (X - 1) f(X)$；
这里将 $T$ 定义为 $K$-线性映射，`toFun` 即左乘 $X - 1$。 -/
noncomputable def T (K : Type*) [Field K] : V K →ₗ[K] W K where
  toFun f := ⟨(X - 1 : K[X]) * (f : K[X]), by
    rw [W, Polynomial.mem_degreeLE]
    calc degree ((X - 1 : K[X]) * (f : K[X]))
        ≤ degree (X - 1 : K[X]) + degree (f : K[X]) := degree_mul_le _ _
      _ ≤ 1 + 2 := by
          gcongr
          · simpa using (Polynomial.degree_X_sub_C_le (1 : K))
          · exact Polynomial.mem_degreeLE.mp f.2
      _ = 3 := by norm_num⟩
  map_add' f g := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' c f := by
    apply Subtype.ext
    change (X - 1 : K[X]) * (c • (f : K[X])) = c • ((X - 1 : K[X]) * (f : K[X]))
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    ring

/-- 第 5(iii) 题给定的多项式 $f(X) = 1 + 2X + 3X^2 \in V$。 -/
noncomputable def f0 (K : Type*) [Field K] : V K :=
  ⟨1 + 2 * X + 3 * X ^ 2, by
    have h1 : (1 : K[X]) ∈ V K := by simp [V, Polynomial.mem_degreeLE]
    have hX : (X : K[X]) ∈ V K := by simp [V, Polynomial.mem_degreeLE]
    have hX2 : (X ^ 2 : K[X]) ∈ V K := by simp [V, Polynomial.mem_degreeLE]
    have h : (1 + 2 * X + 3 * X ^ 2 : K[X]) =
        (1 : K[X]) + (2 : K) • (X : K[X]) + (3 : K) • (X ^ 2 : K[X]) := by
      simp [Polynomial.smul_eq_C_mul, C_ofNat]
    rw [h]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ (2 : K) hX))
      (Submodule.smul_mem _ (3 : K) hX2)⟩

/-- $V$ 中多项式 $g$ 在有序基 $B = (1, X, X^2)$ 下的坐标向量
$(c_0, c_1, c_2)^{\mathsf T}$，即 $g = c_0 \cdot 1 + c_1 X + c_2 X^2$
的唯一系数向量；按 $i \mapsto \operatorname{coeff}(g, i)$（$i = 0, 1, 2$）取系数。 -/
noncomputable def coordB (K : Type*) [Field K] (g : V K) : Fin 3 → K :=
  fun i => (g : K[X]).coeff i

/-- $W$ 中多项式 $g$ 在有序基 $C = (1, X, X^2, X^3)$ 下的坐标向量
$(c_0, c_1, c_2, c_3)^{\mathsf T}$，即
$g = c_0 \cdot 1 + c_1 X + c_2 X^2 + c_3 X^3$ 的唯一系数向量；
按 $i \mapsto \operatorname{coeff}(g, i)$（$i = 0, 1, 2, 3$）取系数。 -/
noncomputable def coordC (K : Type*) [Field K] (g : W K) : Fin 4 → K :=
  fun i => (g : K[X]).coeff i

/-- $W$ 中多项式 $g$ 在有序基 $D = (X^3, X^2, X, 1)$ 下的坐标向量
$(d_0, d_1, d_2, d_3)^{\mathsf T}$，即
$g = d_0 X^3 + d_1 X^2 + d_2 X + d_3 \cdot 1$ 的唯一系数向量；
按 $i \mapsto \operatorname{coeff}(g, 3 - i)$（$i = 0, 1, 2, 3$）取系数，
故 $i = 0, 1, 2, 3$ 分别对应 $X^3, X^2, X, 1$ 的系数。 -/
noncomputable def coordD (K : Type*) [Field K] (g : W K) : Fin 4 → K :=
  fun i => (g : K[X]).coeff (3 - (i : ℕ))

/-- 线性映射 $S : V \to W$ 在有序基 $B, C$ 下的矩阵表示 $M_{B,C}(S)$，
采用**列坐标约定**：第 $j$ 列（$j = 0, 1, 2$，对应 $b_j = 1, X, X^2$）为
$S(b_j)$ 在有序基 $C = (1, X, X^2, X^3)$ 下的坐标向量
`coordC K (S (basisB K j))`；即
$(M_{B,C}(S))_{i,j} = \operatorname{coordC}(S(b_j))_i$。
它是 $4 \times 3$ 矩阵（行数 $\dim W = 4$，列数 $\dim V = 3$）。 -/
noncomputable def matrixBC (K : Type*) [Field K] (S : V K →ₗ[K] W K) :
    Matrix (Fin 4) (Fin 3) K :=
  fun i j => coordC K (S (basisB K j)) i

/-- 线性映射 $S : V \to W$ 在有序基 $B, D$ 下的矩阵表示 $M_{B,D}(S)$，
采用**列坐标约定**：第 $j$ 列（$j = 0, 1, 2$，对应 $b_j = 1, X, X^2$）为
$S(b_j)$ 在有序基 $D = (X^3, X^2, X, 1)$ 下的坐标向量
`coordD K (S (basisB K j))`；即
$(M_{B,D}(S))_{i,j} = \operatorname{coordD}(S(b_j))_i$。
它是 $4 \times 3$ 矩阵（行数 $\dim W = 4$，列数 $\dim V = 3$）。 -/
noncomputable def matrixBD (K : Type*) [Field K] (S : V K →ₗ[K] W K) :
    Matrix (Fin 4) (Fin 3) K :=
  fun i j => coordD K (S (basisB K j)) i

end

end awesome_exams.ma107.midterm.y2025_fall.p5
