module

public import awesome_exams.ma103.midterm.y2025_spring.p7.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p7

open scoped Matrix

/-- 若线性映射 `f` 限制在子空间 `S` 上的核维数为 `1`，且 `dim S = dim (range f) + 1`，
则将 `f` 定义域限制到 `S`、值域限制到 `range f` 所得的线性映射是满射。 -/
private lemma surjective_restrict_of_ker_finrank
    {f : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {S : Submodule ℝ (Fin 6 → ℝ)}
    (hS : Module.finrank ℝ ↥S = Module.finrank ℝ ↥(LinearMap.range f) + 1)
    (hker : Module.finrank ℝ ↥(LinearMap.ker f ⊓ S) = 1) :
    Function.Surjective
      ((f.domRestrict S).codRestrict (LinearMap.range f) (fun c => ⟨c, rfl⟩)) := by
  let g : ↥S →ₗ[ℝ] ↥(LinearMap.range f) :=
    (f.domRestrict S).codRestrict (LinearMap.range f) (fun c => ⟨c, rfl⟩)
  have hg_ker : LinearMap.ker g = Submodule.comap S.subtype (LinearMap.ker f) := by
    rw [show LinearMap.ker g = LinearMap.ker (f.domRestrict S) from
      LinearMap.ker_codRestrict _ _ _, LinearMap.ker_domRestrict]
  have hcomap_eq : Submodule.comap S.subtype (LinearMap.ker f ⊓ S) =
      Submodule.comap S.subtype (LinearMap.ker f) := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
  have hg_ker_fin : Module.finrank ℝ ↥(LinearMap.ker g) = 1 := by
    rw [hg_ker]
    have hfe := (Submodule.comapSubtypeEquivOfLe
      (inf_le_right : LinearMap.ker f ⊓ S ≤ S)).finrank_eq
    rw [hcomap_eq] at hfe
    exact hfe.trans hker
  have hg_range_fin : Module.finrank ℝ ↥(LinearMap.range g) =
      Module.finrank ℝ ↥(LinearMap.range f) := by
    have h := g.finrank_range_add_finrank_ker
    rw [hg_ker_fin] at h
    omega
  suffices hg : Function.Surjective g from hg
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  have htop : Module.finrank ℝ ↥(⊤ : Submodule ℝ ↥(LinearMap.range f)) =
      Module.finrank ℝ ↥(LinearMap.range f) := by simp
  rw [htop, hg_range_fin]

@[expose] public section

/-- 第七大题：利用列空间直和分解构造基底之间的可逆变换。 -/
theorem p7 : p7_stmt := by
  intro A B hA hB hAB
  have hU : Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) = 2 := hA
  have hV : Module.finrank ℝ ↥(LinearMap.range B.mulVecLin) = 3 := hB
  have hAB' : Module.finrank ℝ ↥(LinearMap.range (A + B).mulVecLin) = 5 := hAB
  have hfin5 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  have hfin6 : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
  -- 阶段 1：由秩条件推出 range A 与 range B 构成直和（交为 ⊥、和为 ⊤）。
  have hsup_le : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup.mpr ⟨A.mulVec x, ⟨x, rfl⟩, B.mulVec x, ⟨x, rfl⟩, ?_⟩
    simp
  have hsup_fin_le : Module.finrank ℝ
      ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤ 5 := by
    have h1 := Submodule.finrank_le
      (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin)
    omega
  have hrange_fin_le := Submodule.finrank_mono hsup_le
  have hsup_fin : Module.finrank ℝ
      ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) = 5 := by omega
  have hsup_top : LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    have htop5 : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Fin 5 → ℝ)) = 5 := by simp
    rw [hsup_fin, htop5]
  have hinf_bot : LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    rw [hsup_fin, hU, hV] at hgrass
    have h0 : Module.finrank ℝ
        ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  have hcompl : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin) := by
    constructor
    · exact disjoint_iff_inf_le.mpr (by rw [hinf_bot])
    · exact codisjoint_iff_le_sup.mpr (by rw [hsup_top])
  -- 核空间维数：dim ker A = 4, dim ker B = 3, dim (ker A ∩ ker B) = 1。
  have hKA_rn := A.mulVecLin.finrank_range_add_finrank_ker
  have hKB_rn := B.mulVecLin.finrank_range_add_finrank_ker
  have hKAB_rn := (A + B).mulVecLin.finrank_range_add_finrank_ker
  have hKA_fin : Module.finrank ℝ ↥(LinearMap.ker A.mulVecLin) = 4 := by omega
  have hKB_fin : Module.finrank ℝ ↥(LinearMap.ker B.mulVecLin) = 3 := by omega
  have hkerAB_fin : Module.finrank ℝ ↥(LinearMap.ker (A + B).mulVecLin) = 1 := by omega
  have hsupK_fin_le : Module.finrank ℝ
      ↥(LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin) ≤ 6 := by
    have h1 := Submodule.finrank_le
      (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin)
    omega
  have hKinf_inf_KAB : LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin ≤
      LinearMap.ker (A + B).mulVecLin := by
    intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker]
    simp [Matrix.mulVecLin, hx.1, hx.2]
  have hKinf_le : Module.finrank ℝ
      ↥(LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin) ≤ 1 := by
    have := Submodule.finrank_mono hKinf_inf_KAB
    omega
  have hKsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)
  have hKinf_fin : Module.finrank ℝ
      ↥(LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin) = 1 := by omega
  -- 阶段 2：取列空间基底，并构造在 A、B 下分别映到这些基向量且落在对方核中的向量。
  let bu : Module.Basis (Fin 2) ℝ ↥(LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ _ hU
  let bv : Module.Basis (Fin 3) ℝ ↥(LinearMap.range B.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ _ hV
  have hsurjA := surjective_restrict_of_ker_finrank
    (f := A.mulVecLin) (S := LinearMap.ker B.mulVecLin) (by omega) hKinf_fin
  have hsurjB := surjective_restrict_of_ker_finrank
    (f := B.mulVecLin) (S := LinearMap.ker A.mulVecLin) (by omega) (by
      rw [inf_comm]; exact hKinf_fin)
  have hpreA : ∀ k : Fin 2, ∃ x : ↥(LinearMap.ker B.mulVecLin),
      A.mulVecLin (x : Fin 6 → ℝ) =
        ((bu k : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := by
    intro k
    obtain ⟨x, hx⟩ := hsurjA (bu k)
    exact ⟨x, congrArg Subtype.val hx⟩
  have hpreB : ∀ k : Fin 3, ∃ x : ↥(LinearMap.ker A.mulVecLin),
      B.mulVecLin (x : Fin 6 → ℝ) =
        ((bv k : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := by
    intro k
    obtain ⟨x, hx⟩ := hsurjB (bv k)
    exact ⟨x, congrArg Subtype.val hx⟩
  choose xA hxA using hpreA
  choose xB hxB using hpreB
  have hKne : LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hbot
    have h0 := Submodule.finrank_eq_zero.mpr hbot
    omega
  obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  let fvec : Fin 6 → (Fin 6 → ℝ) :=
    ![(xA 0 : Fin 6 → ℝ), (xA 1 : Fin 6 → ℝ), w,
      (xB 0 : Fin 6 → ℝ), (xB 1 : Fin 6 → ℝ), (xB 2 : Fin 6 → ℝ)]
  have hA0 : A.mulVecLin (fvec 0) = ((bu 0 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := hxA 0
  have hA1 : A.mulVecLin (fvec 1) = ((bu 1 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := hxA 1
  have hA2 : A.mulVecLin (fvec 2) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).1
  have hA3 : A.mulVecLin (fvec 3) = 0 := LinearMap.mem_ker.mp (xB 0).property
  have hA4 : A.mulVecLin (fvec 4) = 0 := LinearMap.mem_ker.mp (xB 1).property
  have hA5 : A.mulVecLin (fvec 5) = 0 := LinearMap.mem_ker.mp (xB 2).property
  have hB0 : B.mulVecLin (fvec 0) = 0 := LinearMap.mem_ker.mp (xA 0).property
  have hB1 : B.mulVecLin (fvec 1) = 0 := LinearMap.mem_ker.mp (xA 1).property
  have hB2 : B.mulVecLin (fvec 2) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
  have hB3 : B.mulVecLin (fvec 3) = ((bv 0 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := hxB 0
  have hB4 : B.mulVecLin (fvec 4) = ((bv 1 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := hxB 1
  have hB5 : B.mulVecLin (fvec 5) = ((bv 2 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := hxB 2
  have hulin : LinearIndependent ℝ (fun k : Fin 2 =>
      ((bu k : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ)) :=
    bu.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype
      (Submodule.ker_subtype _)
  have hvin : LinearIndependent ℝ (fun k : Fin 3 =>
      ((bv k : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ)) :=
    bv.linearIndependent.map' (LinearMap.range B.mulVecLin).subtype
      (Submodule.ker_subtype _)
  have hflin : LinearIndependent ℝ fvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hAimg := congrArg A.mulVecLin hc
    rw [map_sum, map_zero] at hAimg
    simp only [map_smul] at hAimg
    rw [Fin.sum_univ_six] at hAimg
    rw [hA0, hA1, hA2, hA3, hA4, hA5] at hAimg
    simp only [smul_zero, add_zero] at hAimg
    have hBimg := congrArg B.mulVecLin hc
    rw [map_sum, map_zero] at hBimg
    simp only [map_smul] at hBimg
    rw [Fin.sum_univ_six] at hBimg
    rw [hB0, hB1, hB2, hB3, hB4, hB5] at hBimg
    simp only [smul_zero, zero_add] at hBimg
    have hu_eq : c 0 • ((bu 0 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) +
        c 1 • ((bu 1 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) = 0 := by
      simpa [add_assoc] using hAimg
    have hcu := (Fintype.linearIndependent_iff.mp hulin) ![c 0, c 1]
      (by rw [Fin.sum_univ_two]; exact hu_eq)
    have hv_eq : c 3 • ((bv 0 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) +
        c 4 • ((bv 1 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) +
        c 5 • ((bv 2 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) = 0 := hBimg
    have hcv := (Fintype.linearIndependent_iff.mp hvin) ![c 3, c 4, c 5]
      (by rw [Fin.sum_univ_three]; exact hv_eq)
    have c0z : c 0 = 0 := by simpa using hcu 0
    have c1z : c 1 = 0 := by simpa using hcu 1
    have c3z : c 3 = 0 := by simpa using hcv 0
    have c4z : c 4 = 0 := by simpa using hcv 1
    have c5z : c 5 = 0 := by simpa using hcv 2
    have hc2 : c 2 • w = 0 := by
      rw [Fin.sum_univ_six] at hc
      have hf0 : fvec 0 = (xA 0 : Fin 6 → ℝ) := rfl
      have hf1 : fvec 1 = (xA 1 : Fin 6 → ℝ) := rfl
      have hf2 : fvec 2 = w := rfl
      have hf3 : fvec 3 = (xB 0 : Fin 6 → ℝ) := rfl
      have hf4 : fvec 4 = (xB 1 : Fin 6 → ℝ) := rfl
      have hf5 : fvec 5 = (xB 2 : Fin 6 → ℝ) := rfl
      rw [hf0, hf1, hf2, hf3, hf4, hf5, c0z, c1z, c3z, c4z, c5z] at hc
      simpa using hc
    rcases smul_eq_zero.mp hc2 with h | h
    · have ci : c i = c 2 := by fin_cases i <;> simp_all
      exact ci.trans h
    · exact absurd h hw_ne
  let bQ : Module.Basis (Fin 6) ℝ (Fin 6 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hflin
      (by simp [Module.finrank_fintype_fun_eq_card])
  have hbQ : ∀ k : Fin 6, bQ k = fvec k := by
    intro k
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hflin
      (by simp [Module.finrank_fintype_fun_eq_card] :
        Fintype.card (Fin 6) = Module.finrank ℝ (Fin 6 → ℝ))) k
  -- 构造输出空间基底 bP：前 2 个基向量来自 range A，后 3 个来自 range B。
  let bP : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
    ((bu.prod bv).map (Submodule.prodEquivOfIsCompl _ _ hcompl)).reindex finSumFinEquiv
  have h_inl : ∀ k : Fin 2, bP ((finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inl k)) =
      ((bu k : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := by
    intro k
    change ((bu.prod bv).map (Submodule.prodEquivOfIsCompl _ _ hcompl)).reindex finSumFinEquiv
      ((finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inl k)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
    have hp : (bu.prod bv) (Sum.inl k) = (bu k, 0) := by
      apply Prod.ext
      · exact Module.Basis.prod_apply_inl_fst _ _ _
      · exact Module.Basis.prod_apply_inl_snd _ _ _
    rw [hp]
    simp [Submodule.coe_prodEquivOfIsCompl']
  have h_inr : ∀ j : Fin 3, bP ((finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr j)) =
      ((bv j : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := by
    intro j
    change ((bu.prod bv).map (Submodule.prodEquivOfIsCompl _ _ hcompl)).reindex finSumFinEquiv
      ((finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr j)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
    have hp : (bu.prod bv) (Sum.inr j) = (0, bv j) := by
      apply Prod.ext
      · exact Module.Basis.prod_apply_inr_fst _ _ _
      · exact Module.Basis.prod_apply_inr_snd _ _ _
    rw [hp]
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hbP0 : bP 0 = ((bu 0 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := by
    have h := h_inl 0
    rwa [show (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inl (0 : Fin 2)) = 0 from rfl] at h
  have hbP1 : bP 1 = ((bu 1 : ↥(LinearMap.range A.mulVecLin)) : Fin 5 → ℝ) := by
    have h := h_inl 1
    rwa [show (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inl (1 : Fin 2)) = 1 from rfl] at h
  have hbP2 : bP 2 = ((bv 0 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := by
    have h := h_inr 0
    rwa [show (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr (0 : Fin 3)) = 2 from rfl] at h
  have hbP3 : bP 3 = ((bv 1 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := by
    have h := h_inr 1
    rwa [show (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr (1 : Fin 3)) = 3 from rfl] at h
  have hbP4 : bP 4 = ((bv 2 : ↥(LinearMap.range B.mulVecLin)) : Fin 5 → ℝ) := by
    have h := h_inr 2
    rwa [show (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr (2 : Fin 3)) = 4 from rfl] at h
  -- 阶段 4：组装 P、Q 并验证行列式非零与两个矩阵等式。
  let P : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' bP.equivFun.toLinearMap
  let Q : Matrix (Fin 6) (Fin 6) ℝ := LinearMap.toMatrix' bQ.equivFun.symm.toLinearMap
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · have hPPinv : P * (LinearMap.toMatrix' bP.equivFun.symm.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : bP.equivFun.toLinearMap.comp bP.equivFun.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => bP.equivFun.apply_symm_apply x
      rw [hcomp, LinearMap.toMatrix'_id]
    have hd := congrArg Matrix.det hPPinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    intro h
    rw [h, zero_mul] at hd
    exact zero_ne_one hd
  · have hQQinv : Q * (LinearMap.toMatrix' bQ.equivFun.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : bQ.equivFun.symm.toLinearMap.comp bQ.equivFun.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => bQ.equivFun.symm_apply_apply x
      rw [hcomp, LinearMap.toMatrix'_id]
    have hd := congrArg Matrix.det hQQinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    intro h
    rw [h, zero_mul] at hd
    exact zero_ne_one hd
  · have hbP_basis : ∀ k : Fin 5, bP.equivFun (bP k) = Pi.basisFun ℝ (Fin 5) k := by
      intro k
      funext i
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    have hbQ_basis : ∀ k : Fin 6, bQ.equivFun (bQ k) = Pi.basisFun ℝ (Fin 6) k := by
      intro k
      funext i
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    have hbQ_e : ∀ j : Fin 6, bQ.equivFun.symm ((Pi.basisFun ℝ (Fin 6)) j) = bQ j := by
      intro j
      rw [← hbQ_basis j, LinearEquiv.symm_apply_apply]
    have hA_bQ0 : A.mulVecLin (bQ 0) = bP 0 := by rw [hbQ 0, hbP0]; exact hA0
    have hA_bQ1 : A.mulVecLin (bQ 1) = bP 1 := by rw [hbQ 1, hbP1]; exact hA1
    have hA_bQ2 : A.mulVecLin (bQ 2) = 0 := by rw [hbQ 2]; exact hA2
    have hA_bQ3 : A.mulVecLin (bQ 3) = 0 := by rw [hbQ 3]; exact hA3
    have hA_bQ4 : A.mulVecLin (bQ 4) = 0 := by rw [hbQ 4]; exact hA4
    have hA_bQ5 : A.mulVecLin (bQ 5) = 0 := by rw [hbQ 5]; exact hA5
    have hL_A : (bP.equivFun.toLinearMap.comp A.mulVecLin).comp bQ.equivFun.symm.toLinearMap =
        Matrix.toLin' matJ1 := by
      apply (Pi.basisFun ℝ (Fin 6)).ext
      intro j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbQ_e]
      all_goals first
        | (rw [hA_bQ0, hbP_basis]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hA_bQ1, hbP_basis]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hA_bQ2, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hA_bQ3, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hA_bQ4, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hA_bQ5, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ1, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
    calc P * A * Q
        = LinearMap.toMatrix'
            ((bP.equivFun.toLinearMap.comp A.mulVecLin).comp bQ.equivFun.symm.toLinearMap) := by
          rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
            show LinearMap.toMatrix' A.mulVecLin = A from LinearMap.toMatrix'_toLin' A]
      _ = LinearMap.toMatrix' (Matrix.toLin' matJ1) := by rw [hL_A]
      _ = matJ1 := LinearMap.toMatrix'_toLin' matJ1
  · have hbP_basis : ∀ k : Fin 5, bP.equivFun (bP k) = Pi.basisFun ℝ (Fin 5) k := by
      intro k
      funext i
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    have hbQ_basis : ∀ k : Fin 6, bQ.equivFun (bQ k) = Pi.basisFun ℝ (Fin 6) k := by
      intro k
      funext i
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    have hbQ_e : ∀ j : Fin 6, bQ.equivFun.symm ((Pi.basisFun ℝ (Fin 6)) j) = bQ j := by
      intro j
      rw [← hbQ_basis j, LinearEquiv.symm_apply_apply]
    have hB_bQ0 : B.mulVecLin (bQ 0) = 0 := by rw [hbQ 0]; exact hB0
    have hB_bQ1 : B.mulVecLin (bQ 1) = 0 := by rw [hbQ 1]; exact hB1
    have hB_bQ2 : B.mulVecLin (bQ 2) = 0 := by rw [hbQ 2]; exact hB2
    have hB_bQ3 : B.mulVecLin (bQ 3) = bP 2 := by rw [hbQ 3, hbP2]; exact hB3
    have hB_bQ4 : B.mulVecLin (bQ 4) = bP 3 := by rw [hbQ 4, hbP3]; exact hB4
    have hB_bQ5 : B.mulVecLin (bQ 5) = bP 4 := by rw [hbQ 5, hbP4]; exact hB5
    have hL_B : (bP.equivFun.toLinearMap.comp B.mulVecLin).comp bQ.equivFun.symm.toLinearMap =
        Matrix.toLin' matJ2 := by
      apply (Pi.basisFun ℝ (Fin 6)).ext
      intro j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbQ_e]
      all_goals first
        | (rw [hB_bQ0, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hB_bQ1, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hB_bQ2, map_zero]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hB_bQ3, hbP_basis]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hB_bQ4, hbP_basis]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
        | (rw [hB_bQ5, hbP_basis]; ext i; fin_cases i <;>
            norm_num [matJ2, Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_six,
              Pi.basisFun_apply, Pi.single_apply])
    calc P * B * Q
        = LinearMap.toMatrix'
            ((bP.equivFun.toLinearMap.comp B.mulVecLin).comp bQ.equivFun.symm.toLinearMap) := by
          rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
            show LinearMap.toMatrix' B.mulVecLin = B from LinearMap.toMatrix'_toLin' B]
      _ = LinearMap.toMatrix' (Matrix.toLin' matJ2) := by rw [hL_B]
      _ = matJ2 := LinearMap.toMatrix'_toLin' matJ2

end

end awesome_exams.ma103.midterm.y2025_spring.p7
