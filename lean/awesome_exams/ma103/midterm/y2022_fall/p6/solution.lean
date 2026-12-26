module

public import awesome_exams.ma103.midterm.y2022_fall.p6.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p6

public section

private lemma rank_vecMulVec_eq_one {n : ℕ} (u v : Fin n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.rank (Matrix.vecMulVec u v) = 1 := by
  have hle : Matrix.rank (Matrix.vecMulVec u v) ≤ 1 := Matrix.rank_vecMulVec_le u v
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; exact hu (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; exact hv (funext h)
  have hsub := Matrix.rank_submatrix_le (Matrix.vecMulVec u v)
    (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hsub_eq : Matrix.rank
      ((Matrix.vecMulVec u v).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) = 1 := by
    have heq : (Matrix.vecMulVec u v).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
        = (u i * v j) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.vecMulVec]
    rw [heq]; exact Matrix.rank_of_det_ne_zero (by simp [mul_ne_zero hi hj])
  omega

private noncomputable def emb {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] Fin 1 ⊕ Fin n → ℝ where
  toFun w := Sum.elim 0 w
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

private lemma emb_injective {n : ℕ} : Function.Injective (emb (n := n)) := by
  intro a b h
  funext i
  have h' := congrFun h (.inr i)
  simpa [emb] using h'

private lemma mulVec_block_inl {n : ℕ} (u v : Fin n → ℝ) (x : Fin 1 ⊕ Fin n → ℝ)
    (i : Fin 1) :
    Matrix.mulVec (blockMat u v) x (.inl i) = (∑ k, u k * v k) * x (.inl 0) := by
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  simp [blockMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_block_inr {n : ℕ} (u v : Fin n → ℝ) (x : Fin 1 ⊕ Fin n → ℝ)
    (i : Fin n) :
    Matrix.mulVec (blockMat u v) x (.inr i) =
      Matrix.mulVec (Matrix.vecMulVec v u) (fun k => x (.inr k)) i := by
  simp [blockMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rank_blockMat {n : ℕ} (u v : Fin n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.rank (blockMat u v) = (if (∑ i, u i * v i) = 0 then 1 else 2) := by
  classical
  set s : ℝ := ∑ i, u i * v i with hsdef
  set L : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.range (Matrix.mulVecLin (Matrix.vecMulVec v u)) with hLdef
  have hD : Module.finrank ℝ L = 1 := rank_vecMulVec_eq_one v u hv hu
  let Q : Submodule ℝ (Fin 1 ⊕ Fin n → ℝ) := L.map emb
  have hQfin : Module.finrank ℝ Q = 1 := by
    have hinj : Function.Injective (emb.domRestrict L) := by
      intro a b h
      apply Subtype.ext
      apply emb_injective
      exact h
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h1
    exact h1.trans hD
  set v0 : Fin 1 ⊕ Fin n → ℝ := Sum.elim 1 0 with hv0def
  have hdecomp : ∀ y ∈ LinearMap.range (blockMat u v).mulVecLin,
      ∃ w ∈ L, y = (y (.inl 0)) • v0 + emb w := by
    rintro y ⟨x, hx⟩
    subst hx
    refine ⟨fun k => Matrix.mulVec (blockMat u v) x (.inr k), ?_, ?_⟩
    · exact ⟨fun k => x (.inr k), by
        funext i
        exact (mulVec_block_inr u v x i).symm⟩
    · funext idx
      cases idx with
      | inl i =>
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        have hl := mulVec_block_inl u v x 0
        change (Matrix.mulVec (blockMat u v) x (.inl 0)) =
          (Matrix.mulVec (blockMat u v) x (.inl 0)) • v0 (.inl 0) + emb _ (.inl 0)
        rw [hl]
        simp [hv0def, emb]
      | inr i =>
        simp [hv0def, emb]
  have hemb_mem : ∀ w ∈ L, emb w ∈ LinearMap.range (blockMat u v).mulVecLin := by
    intro w hw
    obtain ⟨z, hz⟩ := hw
    subst hz
    refine ⟨Sum.elim 0 z, ?_⟩
    funext idx
    cases idx with
    | inl i =>
      change Matrix.mulVec (blockMat u v) (Sum.elim 0 z) (.inl i) =
        (emb (Matrix.mulVecLin (Matrix.vecMulVec v u) z)) (.inl i)
      rw [mulVec_block_inl]
      simp [emb]
    | inr i =>
      exact mulVec_block_inr u v (Sum.elim 0 z) i
  split_ifs with hs
  · have hrange : LinearMap.range (blockMat u v).mulVecLin = Q := by
      apply le_antisymm
      · intro y hy
        obtain ⟨w, hw, heq⟩ := hdecomp y hy
        have hy0 : y (.inl 0) = 0 := by
          obtain ⟨x, hx⟩ := hy
          subst hx
          rw [Matrix.mulVecLin_apply, mulVec_block_inl, ← hsdef, hs, zero_mul]
        rw [hy0, zero_smul, zero_add] at heq
        rw [heq]
        exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
      · intro y hy
        obtain ⟨w, hwL, hweq⟩ := Submodule.mem_map.mp hy
        rw [← hweq]
        exact hemb_mem w hwL
    rw [Matrix.rank, hrange]
    exact hQfin
  · let P : Submodule ℝ (Fin 1 ⊕ Fin n → ℝ) := ℝ ∙ v0
    have hv0ne : v0 ≠ 0 := by
      intro h
      have h' := congrFun h (.inl 0)
      simp [hv0def] at h'
    have hv0_mem : v0 ∈ LinearMap.range (blockMat u v).mulVecLin := by
      refine ⟨Sum.elim (fun _ => s⁻¹) 0, ?_⟩
      funext idx
      cases idx with
      | inl i =>
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        change Matrix.mulVec (blockMat u v) _ (.inl 0) = v0 (.inl 0)
        rw [mulVec_block_inl]
        simp [hv0def, ← hsdef, hs]
      | inr i =>
        change Matrix.mulVec (blockMat u v) (Sum.elim (fun _ => s⁻¹) 0) (.inr i) = v0 (.inr i)
        rw [mulVec_block_inr]
        simp [hv0def, Matrix.mulVec, dotProduct, Matrix.vecMulVec]
    have hPQ : LinearMap.range (blockMat u v).mulVecLin = P ⊔ Q := by
      apply le_antisymm
      · intro y hy
        obtain ⟨w, hw, heq⟩ := hdecomp y hy
        have h1 : y (.inl 0) • v0 ∈ P :=
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v0)
        have h2 : emb w ∈ Q := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
        have hadd := Submodule.add_mem_sup h1 h2
        rwa [← heq] at hadd
      · refine sup_le ?_ ?_
        · exact Submodule.span_le.mpr (by rintro y (rfl : y = v0); exact hv0_mem)
        · intro y hy
          obtain ⟨w, hwL, hweq⟩ := Submodule.mem_map.mp hy
          rw [← hweq]
          exact hemb_mem w hwL
    have hdisj : Disjoint P Q := by
      rw [Submodule.disjoint_def]
      intro y hyP hyQ
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyP
      subst hc
      obtain ⟨w, _, hweq⟩ := Submodule.mem_map.mp hyQ
      have h0 := congrFun hweq (.inl 0)
      have hc0 : c = 0 := by
        simpa [emb, hv0def] using h0.symm
      rw [hc0, zero_smul]
    have hPfin : Module.finrank ℝ P = 1 := finrank_span_singleton hv0ne
    have hsupfin := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hdisj.eq_bot, finrank_bot, add_zero, hPfin, hQfin] at hsupfin
    rw [Matrix.rank, hPQ]
    omega

theorem p6_1 : p6_1_stmt := by
  intro n u v hu hv
  exact rank_vecMulVec_eq_one u v hu hv

theorem p6_2 : p6_2_stmt := by
  classical
  intro n hn
  have hi0 : (0 : ℕ) < n := by omega
  have hi1 : (1 : ℕ) < n := hn
  let e0 : Fin n → ℝ := Pi.single ⟨0, hi0⟩ 1
  let e1 : Fin n → ℝ := Pi.single ⟨1, hi1⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h' := congrFun h ⟨0, hi0⟩
    simp [e0] at h'
  have he1 : e1 ≠ 0 := by
    intro h
    have h' := congrFun h ⟨1, hi1⟩
    simp [e1] at h'
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    rw [rank_blockMat u v hu hv]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine ⟨e0, e1, he0, he1, ?_⟩
    rw [rank_blockMat _ _ he0 he1]
    have hs : (∑ i, e0 i * e1 i) = 0 := by
      simp [e0, e1, Pi.single_apply]
    rw [hs]
    norm_num
  · refine ⟨e0, e0, he0, he0, ?_⟩
    rw [rank_blockMat _ _ he0 he0]
    have hs : (∑ i, e0 i * e0 i) ≠ 0 := by
      simp [e0, Pi.single_apply]
    simp [hs]

end

end awesome_exams.ma103.midterm.y2022_fall.p6
