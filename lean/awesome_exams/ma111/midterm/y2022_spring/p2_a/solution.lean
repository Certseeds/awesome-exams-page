module

public import awesome_exams.ma111.midterm.y2022_spring.p2_a.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

open Matrix Module

namespace awesome_exams.ma111.midterm.y2022_spring.p2_a

universe u

public section

private lemma mulVecLin_pow_iterate {F : Type u} [Field F]
    (N : Matrix (Fin 5) (Fin 5) F) (m : ℕ) (x : Fin 5 → F) :
    (N ^ m).mulVecLin x = (N.mulVecLin)^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Matrix.mulVecLin_mul, LinearMap.comp_apply, ih, Function.iterate_succ_apply]

private lemma smul_eq_self_eq_zero_of_iterate_eq_zero {F : Type u} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] (f : V →ₗ[F] V) {u : V} (hu : u ≠ 0)
    {c : F} (hfu : f u = c • u) {k : ℕ} (hk : 0 < k) (hfk : f^[k] u = 0) : c = 0 := by
  have hiter : ∀ m : ℕ, f^[m] u = c ^ m • u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hfu, smul_smul, pow_succ]
  have hk0 : k ≠ 0 := by omega
  have h0 : c ^ k • u = 0 := by rw [← hiter k, hfk]
  have hck : c ^ k = 0 := (smul_eq_zero.mp h0).resolve_right hu
  exact (pow_eq_zero_iff hk0).mp hck

private lemma ker_le_range {F : Type u} [Field F] (N : Matrix (Fin 5) (Fin 5) F)
    (hr : N.rank = 3) (hr2 : (N ^ 2).rank = 1) :
    LinearMap.ker N.mulVecLin ≤ LinearMap.range N.mulVecLin := by
  let V := Fin 5 → F
  let f : V →ₗ[F] V := N.mulVecLin
  have hrank : Module.finrank F (LinearMap.range f) = 3 := by
    simpa [f, Matrix.rank] using hr
  have h2lin : (N ^ 2).mulVecLin = f.comp f := by
    rw [pow_two, Matrix.mulVecLin_mul]
  have hrank2 : Module.finrank F (LinearMap.range (f.comp f)) = 1 := by
    have h := hr2
    rw [Matrix.rank] at h
    rw [h2lin] at h
    exact h
  have hfinV : Module.finrank F V = 5 := by
    dsimp [V]
    rw [Module.finrank_fin_fun]
  let K : Submodule F V := LinearMap.ker f
  let I : Submodule F V := LinearMap.range f
  let I2 : Submodule F V := LinearMap.range (f.comp f)
  have hI_fin : Module.finrank F I = 3 := hrank
  have hI2_fin : Module.finrank F I2 = 1 := hrank2
  have hK_fin : Module.finrank F K = 2 := by
    have h := f.finrank_range_add_finrank_ker
    rw [hrank, hfinV] at h
    change Module.finrank F (LinearMap.ker f) = 2
    omega
  have hK_le_I : K ≤ I := by
    let g : I →ₗ[F] V := f.comp I.subtype
    have hg_range : LinearMap.range g = I2 := by
      calc LinearMap.range g
          = Submodule.map f (LinearMap.range I.subtype) := LinearMap.range_comp I.subtype f
        _ = Submodule.map f I := by rw [Submodule.range_subtype]
        _ = LinearMap.range (f.comp f) := by
              change Submodule.map f (LinearMap.range f) = LinearMap.range (f.comp f)
              exact (LinearMap.range_comp f f).symm
    have hker_g_fin : Module.finrank F (LinearMap.ker g) = 2 := by
      have h := g.finrank_range_add_finrank_ker
      rw [hg_range, hI2_fin, hI_fin] at h
      omega
    have hker_map : (LinearMap.ker g).map I.subtype = I ⊓ K := by
      change (LinearMap.ker (f.comp I.subtype)).map I.subtype = I ⊓ K
      rw [LinearMap.ker_comp I.subtype f, Submodule.map_comap_subtype]
    have hIK_fin : Module.finrank F ↥(I ⊓ K) = 2 := by
      have hmap := Submodule.finrank_map_subtype_eq I (LinearMap.ker g)
      rw [hker_map] at hmap
      rw [hmap, hker_g_fin]
    have hIK_eq : I ⊓ K = K := by
      apply Submodule.eq_of_le_of_finrank_eq (inf_le_right : I ⊓ K ≤ K)
      rw [hIK_fin, hK_fin]
    intro x hx
    have hxIK : x ∈ I ⊓ K := by
      rw [hIK_eq]
      exact hx
    exact hxIK.1
  exact hK_le_I

private lemma exists_chain {F : Type u} [Field F] (N : Matrix (Fin 5) (Fin 5) F)
    (hN : IsNilpotentMatrix N) (hr : N.rank = 3) (hr2 : (N ^ 2).rank = 1) :
    ∃ (u0 u1 v3 w v2 : Fin 5 → F),
      u0 ≠ 0 ∧ LinearIndependent F ![u0, u1, v3, w, v2] ∧
      N.mulVecLin u0 = 0 ∧ N.mulVecLin u1 = u0 ∧ N.mulVecLin v3 = u1 ∧
      N.mulVecLin w = 0 ∧ N.mulVecLin v2 = w := by
  let V := Fin 5 → F
  let f : V →ₗ[F] V := N.mulVecLin
  have hrank : Module.finrank F (LinearMap.range f) = 3 := by
    simpa [f, Matrix.rank] using hr
  have h2lin : (N ^ 2).mulVecLin = f.comp f := by
    rw [pow_two, Matrix.mulVecLin_mul]
  have hrank2 : Module.finrank F (LinearMap.range (f.comp f)) = 1 := by
    have h := hr2
    rw [Matrix.rank] at h
    rw [h2lin] at h
    exact h
  have hfinV : Module.finrank F V = 5 := by
    dsimp [V]
    rw [Module.finrank_fin_fun]
  let K : Submodule F V := LinearMap.ker f
  let I : Submodule F V := LinearMap.range f
  let I2 : Submodule F V := LinearMap.range (f.comp f)
  have hI_fin : Module.finrank F I = 3 := hrank
  have hI2_fin : Module.finrank F I2 = 1 := hrank2
  have hK_fin : Module.finrank F K = 2 := by
    have h := f.finrank_range_add_finrank_ker
    rw [hrank, hfinV] at h
    change Module.finrank F (LinearMap.ker f) = 2
    omega
  have hK_le_I : K ≤ I := by
    have h := ker_le_range N hr hr2
    simpa [K, I, f] using h
  -- I2 is 1-dimensional, hence nonzero; choose u0
  have hI2_ne : I2 ≠ ⊥ := by
    intro h
    rw [h] at hI2_fin
    simp at hI2_fin
  obtain ⟨u0, hu0_mem, hu0_ne⟩ := (Submodule.ne_bot_iff I2).mp hI2_ne
  have hspan_fin : Module.finrank F ↥(Submodule.span F {u0}) = 1 :=
    finrank_span_singleton hu0_ne
  have hI2_span : I2 = Submodule.span F {u0} := by
    have hle : Submodule.span F {u0} ≤ I2 := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hu0_mem
    have heq : Submodule.span F {u0} = I2 := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [hspan_fin, hI2_fin]
    exact heq.symm
  -- choose v3 with f (f v3) = u0
  have hu0_mem' : u0 ∈ LinearMap.range (f.comp f) := by
    simpa [I2] using hu0_mem
  obtain ⟨v3, hv3⟩ := hu0_mem'
  let u1 : V := f v3
  have hu1 : f u1 = u0 := hv3
  have hfv3 : f v3 = u1 := rfl
  -- f u0 is in I2
  have hfu0_mem : f u0 ∈ I2 := by
    change f u0 ∈ LinearMap.range (f.comp f)
    refine ⟨f v3, ?_⟩
    change f (f (f v3)) = f u0
    rw [show f (f v3) = u0 from hv3]
  -- hence f u0 = c • u0, and nilpotence forces c = 0
  have hfu0_span : f u0 ∈ Submodule.span F {u0} := by
    rw [← hI2_span]
    exact hfu0_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfu0_span
  obtain ⟨k, hkpos, hk⟩ := hN
  have hfk_iter : f^[k] u0 = 0 := by
    have hNk : (N ^ k).mulVecLin = 0 := by
      rw [hk]
      exact Matrix.mulVecLin_zero
    have h := mulVecLin_pow_iterate N k u0
    rw [hNk] at h
    simpa [f] using h.symm
  have hc0 : c = 0 :=
    smul_eq_self_eq_zero_of_iterate_eq_zero f hu0_ne hc.symm hkpos hfk_iter
  have hfu0_ker : f u0 = 0 := by
    rw [← hc, hc0, zero_smul]
  -- choose w in K not in span {u0}
  have hu0_memK : u0 ∈ K := by
    change u0 ∈ LinearMap.ker f
    exact LinearMap.mem_ker.mpr hfu0_ker
  have hS_le_K : Submodule.span F {u0} ≤ K := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hu0_memK
  have hnotK_le_S : ¬ K ≤ Submodule.span F {u0} := by
    intro hKS
    have hEq : Submodule.span F {u0} = K := le_antisymm hS_le_K hKS
    have hfin_eq : Module.finrank F ↥(Submodule.span F {u0}) = Module.finrank F ↥K := by
      rw [hEq]
    omega
  have hex_w : ∃ w, w ∈ K ∧ w ∉ Submodule.span F {u0} := by
    by_contra h
    apply hnotK_le_S
    intro x hx
    by_contra hxS
    exact h ⟨x, hx, hxS⟩
  obtain ⟨w, hwK, hwS⟩ := hex_w
  have hw_ker : f w = 0 := LinearMap.mem_ker.mp (show w ∈ LinearMap.ker f from hwK)
  have hpair : LinearIndependent F ![u0, w] := by
    rw [LinearIndependent.pair_iff' hu0_ne]
    intro a ha
    exact hwS (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  -- choose v2 with f v2 = w using K ≤ I
  have hwI : w ∈ LinearMap.range f := by
    have := hK_le_I hwK
    simpa [I] using this
  obtain ⟨v2, hv2⟩ := hwI
  -- linear independence of the five vectors
  have hli : LinearIndependent F ![u0, u1, v3, w, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • u0 + g 1 • u1 + g 2 • v3 + g 3 • w + g 4 • v2 = 0 := by
      simpa [Fin.sum_univ_five] using hg
    have h2 : g 2 • u0 = 0 := by
      have h := congrArg (fun x => f (f x)) hg'
      simpa [map_add, map_smul, hfu0_ker, hu1, hfv3, hw_ker, hv2] using h
    have hg2 : g 2 = 0 := (smul_eq_zero.mp h2).resolve_right hu0_ne
    have h1 : g 1 • u0 + g 4 • w = 0 := by
      have h := congrArg (fun x => f x) hg'
      have h' : g 1 • u0 + g 2 • u1 + g 4 • w = 0 := by
        simpa [map_add, map_smul, hfu0_ker, hu1, hfv3, hw_ker, hv2] using h
      rw [hg2, zero_smul, add_zero] at h'
      exact h'
    have hpair_iff := LinearIndependent.pair_iff.mp hpair
    have hg1 : g 1 = 0 := (hpair_iff (g 1) (g 4) h1).1
    have hg4 : g 4 = 0 := (hpair_iff (g 1) (g 4) h1).2
    have h0 : g 0 • u0 + g 3 • w = 0 := by
      rw [hg1, hg2, hg4] at hg'
      simpa using hg'
    have hg0 : g 0 = 0 := (hpair_iff (g 0) (g 3) h0).1
    have hg3 : g 3 = 0 := (hpair_iff (g 0) (g 3) h0).2
    intro i
    fin_cases i <;> simp [hg0, hg1, hg2, hg3, hg4]
  refine ⟨u0, u1, v3, w, v2, hu0_ne, hli, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfu0_ker
  · exact hu1
  · exact hfv3
  · exact hw_ker
  · exact hv2


/-! ### Matrix column construction -/

private def matCols {F : Type u} (q : Fin 5 → (Fin 5 → F)) : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of fun i j => q j i

private lemma matCols_col {F : Type u} (q : Fin 5 → (Fin 5 → F)) : (matCols q).col = q := rfl

private lemma col_mul {F : Type u} [Field F] (A B : Matrix (Fin 5) (Fin 5) F) (j : Fin 5) :
    (A * B).col j = A.mulVec (B.col j) := by
  ext i
  simp [Matrix.col, Matrix.mulVec, Matrix.mul_apply, dotProduct]

private lemma mul_matCols_eq {F : Type u} [Field F] {A : Matrix (Fin 5) (Fin 5) F}
    {q q' : Fin 5 → (Fin 5 → F)}
    (h : ∀ j, A.mulVec (q j) = q' j) : A * matCols q = matCols q' := by
  apply Matrix.col_injective
  funext j
  simpa [col_mul, matCols_col] using h j

private lemma matCols_mul_eq {F : Type u} [Field F] {J : Matrix (Fin 5) (Fin 5) F}
    {q q' : Fin 5 → (Fin 5 → F)}
    (h : ∀ j, (matCols q).mulVec (J.col j) = q' j) : matCols q * J = matCols q' := by
  apply Matrix.col_injective
  funext j
  simpa [col_mul, matCols_col] using h j

private lemma det_ne_zero_of_linearIndependent {F : Type u} [Field F] (q : Fin 5 → (Fin 5 → F))
    (h : LinearIndependent F q) : (matCols q).det ≠ 0 := by
  have hli : LinearIndependent F (matCols q).col := by rw [matCols_col]; exact h
  have hinj : Function.Injective (matCols q).mulVec := Matrix.mulVec_injective_iff.mpr hli
  have hunit : IsUnit (matCols q) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : IsUnit (matCols q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact isUnit_iff_ne_zero.mp hdet

private lemma jordan_col_0 {F : Type u} [Field F] : (jordan F).col 0 = 0 := by
  ext i; fin_cases i <;> simp [jordan, Matrix.col]

private lemma jordan_col_1 {F : Type u} [Field F] :
    (jordan F).col 1 = Pi.single (0 : Fin 5) (1 : F) := by
  ext i; fin_cases i <;> simp [jordan, Matrix.col]

private lemma jordan_col_2 {F : Type u} [Field F] :
    (jordan F).col 2 = Pi.single (1 : Fin 5) (1 : F) := by
  ext i; fin_cases i <;> simp [jordan, Matrix.col]

private lemma jordan_col_3 {F : Type u} [Field F] : (jordan F).col 3 = 0 := by
  ext i; fin_cases i <;> simp [jordan, Matrix.col]

private lemma jordan_col_4 {F : Type u} [Field F] :
    (jordan F).col 4 = Pi.single (3 : Fin 5) (1 : F) := by
  ext i; fin_cases i <;> simp [jordan, Matrix.col]


/-! ### Verification that `jordan F` satisfies the hypotheses -/

private lemma jordan_mulVec {F : Type u} [Field F] (x : Fin 5 → F) :
    (jordan F).mulVec x = ![x 1, x 2, 0, x 4, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, jordan, Fin.sum_univ_five]

private lemma jordan_nilpotent {F : Type u} [Field F] : IsNilpotentMatrix (jordan F) := by
  refine ⟨3, by omega, ?_⟩
  apply Matrix.col_injective
  funext j
  have h : ((jordan F) ^ 3).mulVec (Pi.single j (1 : F)) = ((jordan F) ^ 3).col j :=
    Matrix.mulVec_single_one ((jordan F) ^ 3) j
  rw [← h, pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    jordan_mulVec, jordan_mulVec, jordan_mulVec]
  ext i
  fin_cases i <;> simp

private lemma jordan_rank {F : Type u} [Field F] : (jordan F).rank = 3 := by
  let e0 : Fin 5 → F := Pi.single (0 : Fin 5) (1 : F)
  let e3 : Fin 5 → F := Pi.single (3 : Fin 5) (1 : F)
  have hker : LinearMap.ker (jordan F).mulVecLin = Submodule.span F (Set.range ![e0, e3]) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jordan_mulVec] at hx
      have hx1 : x 1 = 0 := by simpa using congrFun hx 0
      have hx2 : x 2 = 0 := by simpa using congrFun hx 1
      have hx4 : x 4 = 0 := by simpa using congrFun hx 3
      have hdecomp : x = x 0 • e0 + x 3 • e3 := by
        ext i
        fin_cases i <;> simp [e0, e3, hx1, hx2, hx4]
      rw [hdecomp]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro y ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, jordan_mulVec]
      fin_cases k <;> ext i <;> fin_cases i <;> simp [e0, e3]
  have hli : LinearIndependent F ![e0, e3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • e0 + g 1 • e3 = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by simpa [e0, e3] using congrFun hg' 0
    have hg1 : g 1 = 0 := by simpa [e0, e3] using congrFun hg' 3
    intro i
    fin_cases i <;> simp [hg0, hg1]
  have hkerdim : Module.finrank F (LinearMap.ker (jordan F).mulVecLin) = 2 := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hrt := LinearMap.finrank_range_add_finrank_ker (jordan F).mulVecLin
  rw [hkerdim, Module.finrank_fin_fun] at hrt
  rw [Matrix.rank]
  omega

private lemma jordan_sq_mulVec {F : Type u} [Field F] (x : Fin 5 → F) :
    ((jordan F) ^ 2).mulVec x = x 2 • Pi.single (0 : Fin 5) (1 : F) := by
  rw [pow_two, ← Matrix.mulVec_mulVec, jordan_mulVec, jordan_mulVec]
  ext i
  fin_cases i <;> simp

private lemma jordan_sq_rank {F : Type u} [Field F] : ((jordan F) ^ 2).rank = 1 := by
  let e0 : Fin 5 → F := Pi.single (0 : Fin 5) (1 : F)
  have hrange : LinearMap.range ((jordan F) ^ 2).mulVecLin = Submodule.span F {e0} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, jordan_sq_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single (2 : Fin 5) (1 : F), ?_⟩
      rw [Matrix.mulVecLin_apply, jordan_sq_mulVec]
      simp [e0]
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e0] at h0
  rw [Matrix.rank, hrange]
  simpa using finrank_span_singleton (K := F) (V := Fin 5 → F) he0

theorem p2_a : p2_a_stmt.{u} := by
  intro F _
  refine ⟨⟨jordan_nilpotent, jordan_rank, jordan_sq_rank⟩, ?_⟩
  intro N hN hr hr2
  obtain ⟨u0, u1, v3, w, v2, hu0_ne, hli, hfu0, hfu1, hfv3, hfw, hfv2⟩ :=
    exists_chain N hN hr hr2
  let q : Fin 5 → (Fin 5 → F) := ![u0, u1, v3, w, v2]
  let q' : Fin 5 → (Fin 5 → F) := ![0, u0, u1, 0, w]
  let P : Matrix (Fin 5) (Fin 5) F := matCols q
  have hq_li : LinearIndependent F q := by
    simpa [q] using hli
  have hPdet : P.det ≠ 0 := by
    change (matCols q).det ≠ 0
    exact det_ne_zero_of_linearIndependent q hq_li
  have hNP : N * P = matCols q' := by
    apply mul_matCols_eq
    intro j
    fin_cases j
    · simpa [q, q'] using hfu0
    · simpa [q, q'] using hfu1
    · simpa [q, q'] using hfv3
    · simpa [q, q'] using hfw
    · simpa [q, q'] using hfv2
  have hPJ : P * jordan F = matCols q' := by
    apply matCols_mul_eq
    intro j
    fin_cases j
    · change (matCols q).mulVec ((jordan F).col 0) = q' 0
      rw [jordan_col_0, Matrix.mulVec_zero]
      simp [q']
    · change (matCols q).mulVec ((jordan F).col 1) = q' 1
      rw [jordan_col_1, Matrix.mulVec_single_one, matCols_col]
      simp [q, q']
    · change (matCols q).mulVec ((jordan F).col 2) = q' 2
      rw [jordan_col_2, Matrix.mulVec_single_one, matCols_col]
      simp [q, q']
    · change (matCols q).mulVec ((jordan F).col 3) = q' 3
      rw [jordan_col_3, Matrix.mulVec_zero]
      simp [q']
    · change (matCols q).mulVec ((jordan F).col 4) = q' 4
      rw [jordan_col_4, Matrix.mulVec_single_one, matCols_col]
      simp [q, q']
  refine ⟨P, hPdet, ?_⟩
  rw [hNP, hPJ]

end

end awesome_exams.ma111.midterm.y2022_spring.p2_a
