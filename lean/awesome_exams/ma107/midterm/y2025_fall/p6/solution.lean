module

public import awesome_exams.ma107.midterm.y2025_fall.p6.statement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

/-!
# 2025 秋 高等代数 I 期中 第 6 题：解答

设 `T` 是域 `K` 上 `n` 维有限维向量空间 `V` 上的线性变换。按循环
`(i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i)` 证明四条陈述等价，再合成六对两两等价，
从而证明总命题 `p6_1 : p6_1_stmt`。

- `(i) ⇒ (ii)`：`T` 可逆即在自同态环中为可逆元，故为双射，特别地单射；
- `(ii) ⇒ (iii)`：由 (ii) 得 `T` 单射；有限维下 `T` 满射，故线性无关的基像仍线性无关，
  且由 `T` 满射其像张成 `V`；
- `(iii) ⇒ (iv)`：任取一组基，由 (iii) 其像张成 `V`，故 `T` 满射；有限维下 `T` 单射。
  于是对任意 `V = U ⊕ W`，`T(U) ⊓ T(W) = T(U ⊓ W) = 0`，
  `T(U) ⊔ T(W) = T(U ⊔ W) = T(V) = V`；
- `(iv) ⇒ (i)`：取退化分解 `V = V ⊕ {0}`，由 (iv) 得 `T(V) = V`，即 `T` 满射；
  有限维下 `T` 单射，故 `T` 是双射，从而在自同态环中可逆。
-/

namespace awesome_exams.ma107.midterm.y2025_fall.p6

public section

/-! ### 循环蕴含的四个环节 -/

/-- 第 6 题 `(i) ⇒ (ii)`：若 `T` 是可逆变换，则任意非零向量的像非零。 -/
private lemma i_imp_ii {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : p6_i_stmt K V T → p6_ii_stmt K V T := by
  intro hu v hv h0
  have hinj : Function.Injective T := ((Module.End.isUnit_iff T).mp hu).1
  have h : T v = T 0 := by simpa using h0
  exact hv (hinj h)

/-- 第 6 题 `(ii) ⇒ (iii)`：若 `T` 把非零向量映为非零向量，则任意一组基
`v₁, …, vₙ` 的像 `T v₁, …, T vₙ` 仍是一组基。 -/
private lemma ii_imp_iii {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) (T : V →ₗ[K] V) :
    p6_ii_stmt K V T → p6_iii_stmt K V n T := by
  intro hv v hv_basis
  obtain ⟨hli, hspan⟩ := hv_basis
  have hinj : Function.Injective T := by
    intro a b hab
    by_contra hne
    have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h0 : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact hv (a - b) hne' h0
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hli' : LinearIndependent K (fun i => T (v i)) := hli.map' T hker
  have hsurj : Function.Surjective T := (LinearMap.injective_iff_surjective).mp hinj
  have hrange : T.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hspan' : Submodule.span K (Set.range (fun i => T (v i))) = ⊤ := by
    have hmap := Submodule.map_span T (Set.range v)
    rw [hspan, Submodule.map_top, hrange, ← Set.range_comp] at hmap
    exact hmap.symm
  exact ⟨hli', hspan'⟩

/-- 第 6 题 `(iii) ⇒ (iv)`：若任意一组基的像仍是一组基，则对任意直和分解
`V = U ⊕ W` 有 `V = T(U) ⊕ T(W)`。 -/
private lemma iii_imp_iv {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) (T : V →ₗ[K] V) (hn : Module.finrank K V = n) :
    p6_iii_stmt K V n T → p6_iv_stmt K V T := by
  intro h3 U W hUW
  -- 由 (iii) 取一组基 `v : Fin n → V`，其像张成 `V`，故 `T` 满射，进而 `T` 单射。
  have hbasis : ∃ v : Fin n → V, IsBasisFamily K V v := by
    let b0 : Module.Basis (Fin (Module.finrank K V)) K V := Module.finBasis K V
    let b : Module.Basis (Fin n) K V := b0.reindex (finCongr hn)
    exact ⟨⇑b, b.linearIndependent, b.span_eq⟩
  obtain ⟨v, hv⟩ := hbasis
  have hB : IsBasisFamily K V (fun i => T (v i)) := h3 v hv
  have hrange : T.range = ⊤ := by
    have hmap := Submodule.map_span T (Set.range v)
    rw [hv.2, Submodule.map_top, ← Set.range_comp] at hmap
    rw [hmap]
    exact hB.2
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective T := (LinearMap.injective_iff_surjective).mpr hsurj
  have hinf : U.map T ⊓ W.map T = ⊥ := by
    rw [← Submodule.map_inf T hinj, hUW.inf_eq_bot, Submodule.map_bot]
  have hsup : U.map T ⊔ W.map T = ⊤ := by
    rw [← Submodule.map_sup U W T, hUW.sup_eq_top, Submodule.map_top, hrange]
  exact isCompl_iff.mpr ⟨disjoint_iff_inf_le.mpr (le_of_eq hinf),
    codisjoint_iff_le_sup.mpr (le_of_eq hsup.symm)⟩

/-- 第 6 题 `(iv) ⇒ (i)`：若任意直和分解的像仍为直和分解，则 `T` 是可逆变换。 -/
private lemma iv_imp_i {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) :
    p6_iv_stmt K V T → p6_i_stmt K V T := by
  intro h4
  -- 取 `U = V, W = {0}`：由 (iv) 得 `T.range ⊔ ⊥ = ⊤`，即 `T.range = ⊤`。
  have hc : IsCompl T.range ⊥ := by
    have h := h4 ⊤ ⊥ isCompl_top_bot
    simpa [Submodule.map_top, Submodule.map_bot] using h
  have hrange : T.range = ⊤ := by
    have hsup := hc.sup_eq_top
    simpa using hsup
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective T := (LinearMap.injective_iff_surjective).mpr hsurj
  exact (Module.End.isUnit_iff T).mpr ⟨hinj, hsurj⟩

/-! ### 总命题 -/

/-- 第 6 题总命题：对任意域 `K` 上 `n` 维有限维向量空间 `V` 上的线性变换 `T`，
四条陈述 (i)–(iv) 两两等价。 -/
theorem p6_1 : p6_1_stmt := by
  intro K V instK instV instMod n T hnd
  obtain ⟨hfin, hfr⟩ := hnd
  have h12 : p6_i_stmt K V T → p6_ii_stmt K V T := i_imp_ii T
  have h23 : p6_ii_stmt K V T → p6_iii_stmt K V n T := ii_imp_iii n T
  have h34 : p6_iii_stmt K V n T → p6_iv_stmt K V T := iii_imp_iv n T hfr
  have h41 : p6_iv_stmt K V T → p6_i_stmt K V T := iv_imp_i T
  -- 循环 `(i) → (ii) → (iii) → (iv) → (i)` 合成六对两两等价。
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨fun h => h23 (h12 h), fun h => h41 (h34 h)⟩,
    ⟨fun h => h34 (h23 (h12 h)), h41⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨fun h => h34 (h23 h), fun h => h12 (h41 h)⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

end

end awesome_exams.ma107.midterm.y2025_fall.p6
