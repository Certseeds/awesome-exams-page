module

public import awesome_exams.ma103.midterm.y2024_fall.p7.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p7

@[expose] public section

theorem p7_a : p7_a_stmt := by
  intro m n s t A v w hv hvs hw hws
  have hs : s = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A.transpose)) := by
    rw [← hvs]
    simpa using (finrank_span_eq_card hv).symm
  have ht : t = Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) := by
    rw [← hws]
    simpa using (finrank_span_eq_card hw).symm
  have hinf : LinearMap.range (Matrix.mulVecLin A.transpose) ⊓
      LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.mp hx
    rcases hxU with ⟨y, hy⟩
    have hy' : A.transpose.mulVec y = x := by simpa only [Matrix.mulVecLin_apply] using hy
    have hAx : A.mulVec x = 0 := by
      have h : A.mulVecLin x = 0 := hxW
      simpa using h
    apply dotProduct_self_eq_zero.mp
    calc x ⬝ᵥ x = Matrix.vecMul y A ⬝ᵥ x := by
            rw [← Matrix.mulVec_transpose A y, hy']
      _ = y ⬝ᵥ A.mulVec x := (Matrix.dotProduct_mulVec y A x).symm
      _ = 0 := by rw [hAx]; simp
  have hUfin := Matrix.rank_transpose A
  simp only [Matrix.rank] at hUfin
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  have hfinn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hst : s + t = n := by omega
  have hsup : LinearMap.range (Matrix.mulVecLin A.transpose) ⊔
      LinearMap.ker (Matrix.mulVecLin A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Matrix.mulVecLin A.transpose))
      (LinearMap.ker (Matrix.mulVecLin A))
    rw [hinf] at h1
    have hbot : Module.finrank ℝ ↥(⊥ : Submodule ℝ (Fin n → ℝ)) = 0 := by simp
    rw [hbot] at h1
    rw [hfinn]
    omega
  have hleft : ∀ j : Fin s, concatVec v w (Fin.castAdd t j) = v j := by
    intro j
    unfold concatVec
    split
    · rfl
    · rename_i h; exact absurd j.isLt h
  have hright : ∀ k : Fin t, concatVec v w (Fin.natAdd s k) = w k := by
    intro k
    unfold concatVec
    split
    · rename_i h
      have h' : s + k.val < s := by simp [Fin.natAdd] at h
      omega
    · congr 1
      apply Fin.ext
      simp [Fin.natAdd]
  have hLI : LinearIndependent ℝ (concatVec v w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_add] at hg
    simp only [hleft, hright] at hg
    have hP_U : (∑ j : Fin s, g (Fin.castAdd t j) • v j) ∈
        LinearMap.range (Matrix.mulVecLin A.transpose) := by
      rw [← hvs]
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    have hQ_W : (∑ k : Fin t, g (Fin.natAdd s k) • w k) ∈
        LinearMap.ker (Matrix.mulVecLin A) := by
      rw [← hws]
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    have hP_W : (∑ j : Fin s, g (Fin.castAdd t j) • v j) ∈
        LinearMap.ker (Matrix.mulVecLin A) := by
      have hPeq : (∑ j : Fin s, g (Fin.castAdd t j) • v j) =
          -(∑ k : Fin t, g (Fin.natAdd s k) • w k) := eq_neg_of_add_eq_zero_left hg
      rw [hPeq]
      exact Submodule.neg_mem _ hQ_W
    have hP0 : (∑ j : Fin s, g (Fin.castAdd t j) • v j) = 0 := by
      have hmem : (∑ j : Fin s, g (Fin.castAdd t j) • v j) ∈
          LinearMap.range (Matrix.mulVecLin A.transpose) ⊓
            LinearMap.ker (Matrix.mulVecLin A) := Submodule.mem_inf.mpr ⟨hP_U, hP_W⟩
      rw [hinf] at hmem
      simpa using hmem
    have hQ0 : (∑ k : Fin t, g (Fin.natAdd s k) • w k) = 0 := by
      rw [hP0, zero_add] at hg
      exact hg
    have hv' := Fintype.linearIndependent_iff.mp hv (fun j => g (Fin.castAdd t j)) hP0
    have hw' := Fintype.linearIndependent_iff.mp hw (fun k => g (Fin.natAdd s k)) hQ0
    by_cases h : i.val < s
    · have hi : i = Fin.castAdd t ⟨i.val, h⟩ := by apply Fin.ext; rfl
      rw [hi]
      exact hv' ⟨i.val, h⟩
    · have hval : i.val - s < t := by have := i.isLt; omega
      have hi : i = Fin.natAdd s ⟨i.val - s, hval⟩ := by
        apply Fin.ext
        simp [Fin.natAdd]
        omega
      rw [hi]
      exact hw' ⟨i.val - s, hval⟩
  refine ⟨hst, hLI, ?_⟩
  have hle : Submodule.span ℝ (Set.range (concatVec v w)) ≤
      LinearMap.range (Matrix.mulVecLin A.transpose) ⊔
        LinearMap.ker (Matrix.mulVecLin A) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    by_cases h : i.val < s
    · have heq : concatVec v w i = v ⟨i.val, h⟩ := by
        unfold concatVec; simp [h]
      rw [heq]
      apply Submodule.mem_sup_left
      rw [← hvs]
      exact Submodule.subset_span (Set.mem_range_self _)
    · have heq : concatVec v w i = w ⟨i.val - s, by have := i.isLt; omega⟩ := by
        unfold concatVec; simp [h]
      rw [heq]
      apply Submodule.mem_sup_right
      rw [← hws]
      exact Submodule.subset_span (Set.mem_range_self _)
  have hge : LinearMap.range (Matrix.mulVecLin A.transpose) ⊔
      LinearMap.ker (Matrix.mulVecLin A) ≤
        Submodule.span ℝ (Set.range (concatVec v w)) := by
    apply sup_le
    · rw [← hvs]
      apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd t j, hleft j⟩
    · rw [← hws]
      apply Submodule.span_le.mpr
      rintro x ⟨k, rfl⟩
      exact Submodule.subset_span ⟨Fin.natAdd s k, hright k⟩
  exact (le_antisymm hle hge).trans hsup

theorem p7_b : p7_b_stmt := by
  intro m n A hrank
  have hrange : LinearMap.range (Matrix.mulVecLin A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr : Module.finrank ℝ ↥(LinearMap.range (Matrix.mulVecLin A)) = m := hrank
    rw [hr]
    simp
  have hsurjA : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp hrange y
    exact ⟨x, by simpa only [Matrix.mulVecLin_apply] using hx⟩
  have hAT_ker : A.transpose.mulVecLin.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hATx : A.transpose.mulVec x = 0 := by
      have h : A.transpose.mulVecLin x = 0 := hx
      simpa only [Matrix.mulVecLin_apply] using h
    apply dotProduct_eq_zero_iff.mp
    intro z
    obtain ⟨y, hy⟩ := hsurjA z
    rw [← hy]
    rw [Matrix.dotProduct_mulVec x A y, ← Matrix.mulVec_transpose A x, hATx]
    simp
  have hAT_inj : Function.Injective A.transpose.mulVec := by
    have h := LinearMap.ker_eq_bot.mp hAT_ker
    exact h
  have hM_inj : Function.Injective (A * A.transpose).mulVec := by
    intro x1 x2 hEq
    have hsub : (A * A.transpose).mulVec (x1 - x2) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have h1 : A.transpose.mulVec (x1 - x2) ⬝ᵥ A.transpose.mulVec (x1 - x2) = 0 := by
      calc A.transpose.mulVec (x1 - x2) ⬝ᵥ A.transpose.mulVec (x1 - x2)
          = Matrix.vecMul (x1 - x2) A ⬝ᵥ A.transpose.mulVec (x1 - x2) := by
              rw [← Matrix.mulVec_transpose A (x1 - x2)]
        _ = (x1 - x2) ⬝ᵥ A.mulVec (A.transpose.mulVec (x1 - x2)) :=
              (Matrix.dotProduct_mulVec (x1 - x2) A _).symm
        _ = (x1 - x2) ⬝ᵥ ((A * A.transpose).mulVec (x1 - x2)) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub]; simp
    have hATz : A.transpose.mulVec (x1 - x2) = 0 := dotProduct_self_eq_zero.mp h1
    have h' : A.transpose.mulVec (x1 - x2) = A.transpose.mulVec 0 := by
      simpa using hATz
    exact sub_eq_zero.mp (hAT_inj h')
  have hMlin_inj : Function.Injective ⇑(A * A.transpose).mulVecLin := hM_inj
  have hMlin_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin m → ℝ))).mp hMlin_inj
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨x, hx⟩ := hMlin_surj y
  exact ⟨x, by simpa only [Matrix.mulVecLin_apply] using hx⟩

theorem p7 : p7_stmt := ⟨p7_a, p7_b⟩

end

end awesome_exams.ma103.midterm.y2024_fall.p7
