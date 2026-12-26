module

public import awesome_exams.ma103.midterm.y2023_fall.p6.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p6

@[expose] public section

theorem p6 : p6_stmt := by
  classical
  intro m n p q A B C
  set M := Matrix.fromBlocks A B (0 : Matrix (Fin q) (Fin n) ℝ) C with hM
  set SA := LinearMap.range A.mulVecLin with hSA
  set SC := LinearMap.range C.mulVecLin with hSC
  set SM := LinearMap.range M.mulVecLin with hSM
  set r := Module.finrank ℝ SA with hr
  set s := Module.finrank ℝ SC with hs
  let bA : Module.Basis (Fin r) ℝ SA := Module.finBasis ℝ SA
  let bC : Module.Basis (Fin s) ℝ SC := Module.finBasis ℝ SC
  have hpreA : ∀ i, ∃ x : Fin n → ℝ, A.mulVec x = (bA i : Fin m → ℝ) := by
    intro i
    obtain ⟨x, hx⟩ := (bA i).property
    exact ⟨x, by simpa [Matrix.mulVecLin_apply] using hx⟩
  have hpreC : ∀ k, ∃ w : Fin p → ℝ, C.mulVec w = (bC k : Fin q → ℝ) := by
    intro k
    obtain ⟨w, hw⟩ := (bC k).property
    exact ⟨w, by simpa [Matrix.mulVecLin_apply] using hw⟩
  choose xA hxA using hpreA
  choose wC hwC using hpreC
  set u : Fin r → (Fin m ⊕ Fin q → ℝ) :=
    fun i => Sum.elim (bA i : Fin m → ℝ) (0 : Fin q → ℝ) with hu_def
  set v : Fin s → (Fin m ⊕ Fin q → ℝ) :=
    fun k => Sum.elim (B.mulVec (wC k)) (bC k : Fin q → ℝ) with hv_def
  have hu_eq : ∀ i, u i = M.mulVecLin (Sum.elim (xA i) (0 : Fin p → ℝ)) := by
    intro i
    rw [Matrix.mulVecLin_apply, hM, Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl a =>
        simp [hu_def, hxA i, Function.comp_def, Matrix.mulVec, dotProduct]
    | inr b =>
        simp [hu_def, Function.comp_def, Matrix.zero_mulVec, Matrix.mulVec, dotProduct]
  have hv_eq : ∀ k, v k = M.mulVecLin (Sum.elim (0 : Fin n → ℝ) (wC k)) := by
    intro k
    rw [Matrix.mulVecLin_apply, hM, Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl a =>
        simp [hv_def, Function.comp_def, Matrix.mulVec, dotProduct]
    | inr b =>
        simp [hv_def, hwC k, Function.comp_def, Matrix.zero_mulVec]
  have hu_mem : ∀ i, u i ∈ SM := by
    intro i
    rw [hu_eq i]
    exact LinearMap.mem_range_self _ _
  have hv_mem : ∀ k, v k ∈ SM := by
    intro k
    rw [hv_eq k]
    exact LinearMap.mem_range_self _ _
  -- second component of u is zero, of v is bC
  have hv_inr : ∀ k j, v k (Sum.inr j) = (bC k : Fin q → ℝ) j := by
    intro k j
    simp [hv_def]
  have hu_inr : ∀ i j, u i (Sum.inr j) = 0 := by
    intro i j
    simp [hu_def]
  have hu_inl : ∀ i a, u i (Sum.inl a) = (bA i : Fin m → ℝ) a := by
    intro i a
    simp [hu_def]
  have hli : LinearIndependent ℝ (Sum.elim u v : (Fin r ⊕ Fin s) → (Fin m ⊕ Fin q → ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hg_sum : (∑ a : Fin r, g (Sum.inl a) • u a) +
        (∑ b : Fin s, g (Sum.inr b) • v b) = 0 := by
      have := hg
      rw [Fintype.sum_sum_type] at this
      exact this
    -- project to inr to kill the first sum
    have hbeta_sum : ∑ b : Fin s, g (Sum.inr b) • (bC b : Fin q → ℝ) = 0 := by
      funext j
      have h := congrFun hg_sum (Sum.inr j)
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply] at h
      have hzero : ∑ a : Fin r, g (Sum.inl a) • u a (Sum.inr j) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp [hu_def]
      rw [hzero, zero_add] at h
      simpa [hv_inr] using h
    have hg_inr : ∀ b, g (Sum.inr b) = 0 := by
      have hsub : ∑ b : Fin s, g (Sum.inr b) • bC b = 0 := by
        apply Subtype.ext
        simpa using hbeta_sum
      have := Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsub
      intro b
      exact this b
    have halpha_sum : ∑ a : Fin r, g (Sum.inl a) • (bA a : Fin m → ℝ) = 0 := by
      funext a0
      have h := congrFun hg_sum (Sum.inl a0)
      have hzero : ∑ b : Fin s, g (Sum.inr b) • v b (Sum.inl a0) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [hg_inr b]
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply] at h
      rw [hzero, add_zero] at h
      simpa [hu_inl] using h
    have hg_inl : ∀ a, g (Sum.inl a) = 0 := by
      have hsub : ∑ a : Fin r, g (Sum.inl a) • bA a = 0 := by
        apply Subtype.ext
        simpa using halpha_sum
      exact fun a => Fintype.linearIndependent_iff.mp bA.linearIndependent _ hsub a
    rcases t with a | b
    · exact hg_inl a
    · exact hg_inr b
  have hcard : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (Sum.elim u v : (Fin r ⊕ Fin s) → (Fin m ⊕ Fin q → ℝ)))) = r + s := by
    rw [finrank_span_eq_card hli]
    simp [Fintype.card_sum]
  have hle : Submodule.span ℝ
      (Set.range (Sum.elim u v : (Fin r ⊕ Fin s) → (Fin m ⊕ Fin q → ℝ))) ≤ SM := by
    rw [Submodule.span_le]
    rintro y ⟨t, rfl⟩
    cases t with
    | inl a => exact hu_mem a
    | inr b => exact hv_mem b
  have hmono := Submodule.finrank_mono hle
  rw [hcard] at hmono
  change r + s ≤ Module.finrank ℝ SM
  exact hmono

end

end awesome_exams.ma103.midterm.y2023_fall.p6
