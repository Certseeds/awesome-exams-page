module

public import awesome_exams.ma111.midterm.y2022_spring.p1_a.statement

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.style.header false
set_option linter.dupNamespace false

open Module

namespace awesome_exams.ma111.midterm.y2022_spring.p1_a

public section

/-- **第 1 题 (1-A)**：幂等线性变换可对角化。

设 `Q` 是有限维向量空间 `V` 上的幂等线性变换，即 `Q ^ 2 = Q`。则
`V = ⨁ (range Q, ker Q)`：`range Q` 是 `Q` 的特征值 `1` 的特征子空间，`ker Q`
是特征值 `0` 的特征子空间。分别取这两个子空间的基，再沿直和分解拼成 `V` 的基，
即得到由 `Q` 的特征向量组成的基，故 `Q` 可对角化。 -/
theorem p1_a : p1_a_stmt := by
  intro K _ V _ _ _ Q hQ
  -- `Q ^ 2 = Q` 等价于 `Q * Q = Q`，即 `Q` 是幂等元。
  have hQid : IsIdempotentElem Q := by
    simpa [IsIdempotentEnd, IsIdempotentElem, pow_two] using hQ
  -- `range Q`（特征值 `1`）与 `ker Q`（特征值 `0`）构成 `V` 的直和分解。
  let V0 : Submodule K V := LinearMap.range Q
  let V1 : Submodule K V := LinearMap.ker Q
  have hcompl : IsCompl V0 V1 := LinearMap.IsIdempotentElem.isCompl hQid
  -- 分别取 `V0` 与 `V1` 的基。
  let b0 : Basis (Fin (Module.finrank K V0)) K V0 := Module.finBasis K V0
  let b1 : Basis (Fin (Module.finrank K V1)) K V1 := Module.finBasis K V1
  -- 直和分解给出维数等式，从而将 `Fin (finrank V0) ⊕ Fin (finrank V1)` 重编号为
  -- `Fin (finrank V)`。
  have hfin : Module.finrank K V0 + Module.finrank K V1 = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  let e : Fin (Module.finrank K V0) ⊕ Fin (Module.finrank K V1) ≃
      Fin (Module.finrank K V) :=
    finSumFinEquiv.trans (finCongr hfin)
  -- 拼成 `V` 的基。
  let b : Basis (Fin (Module.finrank K V)) K V :=
    ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex e
  -- 特征值函数：在 `V0 = range Q` 上取 `1`，在 `V1 = ker Q` 上取 `0`。
  let d : Fin (Module.finrank K V) → K := fun i =>
    Sum.elim (fun _ : Fin (Module.finrank K V0) => (1 : K))
      (fun _ : Fin (Module.finrank K V1) => (0 : K)) (e.symm i)
  refine ⟨b, d, ?_⟩
  intro i
  cases h : e.symm i with
  | inl j =>
    -- 该基向量落在 `V0 = range Q` 中，故 `Q` 固定它，特征值为 `1`。
    have hbi : b i = (b0 j : V) := by
      simp only [b, Basis.reindex_apply, Basis.map_apply, h, Basis.prod_apply,
        Function.comp_apply, Sum.elim_inl, LinearMap.inl_apply]
      simp [Submodule.coe_prodEquivOfIsCompl']
    have hQb : Q (b0 j : V) = (b0 j : V) :=
      (LinearMap.IsIdempotentElem.mem_range_iff hQid).mp (b0 j).2
    have hdi : d i = 1 := by simp [d, h]
    rw [hbi, hQb, hdi, one_smul]
  | inr j =>
    -- 该基向量落在 `V1 = ker Q` 中，故 `Q` 零化它，特征值为 `0`。
    have hbi : b i = (b1 j : V) := by
      simp only [b, Basis.reindex_apply, Basis.map_apply, h, Basis.prod_apply,
        Function.comp_apply, Sum.elim_inr, LinearMap.inr_apply]
      simp [Submodule.coe_prodEquivOfIsCompl']
    have hQb : Q (b1 j : V) = 0 := LinearMap.mem_ker.mp (b1 j).2
    have hdi : d i = 0 := by simp [d, h]
    rw [hbi, hQb, hdi, zero_smul]

end

end awesome_exams.ma111.midterm.y2022_spring.p1_a
