module

public import awesome_exams.ma111.midterm.y2020_spring.p5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p5

universe u

public section

/-!
# 2020 春 高等代数 II 期中 第 5 题：解答

- `p5_1`：若 `A` 与 `G` 可交换，则 `G` 把 `A` 的每个广义特征子空间
  `A.genEigenspace μ ⊤` 映入自身（由 Mathlib 的
  `Module.End.mapsTo_genEigenspace_of_comm` 直接给出）。
- `p5_2`：反例取 `V = ULift.{u} ℂ × ULift.{u} ℂ`（`p5_2_stmt` 对 `V : Type*` 宇宙多态，
  故用 `ULift` 把反例放到任意宇宙层级 `u`）、`A = 0`、`G(x, y) = (0, y)`、`W = ⊤`。
  `A` 的广义特征子空间 `A.genEigenspace 0 ⊤` 就是 `⊤`，但 `⊤` 不是 `G` 的广义
  特征子空间：`(1, 0)` 与 `(0, 1)` 分别是 `G` 关于特征值 `0` 与 `1` 的特征向量，
  若 `⊤ = G.genEigenspace μ ⊤` 则由广义特征向量的幂零性可推出 `μ = 0` 且 `μ = 1`，
  矛盾。
-/

/-- 第 5-1 题：可交换的线性变换保持彼此（全部）广义特征子空间。 -/
theorem p5_1 : p5_1_stmt.{u} := by
  intro V _ _ _ A G hAG W hW
  obtain ⟨μ, rfl⟩ := hW
  intro x hx
  exact Module.End.mapsTo_genEigenspace_of_comm (f := A) (g := G) hAG μ ⊤ hx

/-! ### 第 5-2 题的反例 -/

/-- 若 `T x = c • x`，则对任意 `k`，`(T ^ k) x = c ^ k • x`。 -/
private lemma pow_apply_of_apply_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (x : V) (c : ℂ) (hT : T x = c • x) :
    ∀ k : ℕ, (T ^ k) x = c ^ k • x
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, pow_apply_of_apply_eq_smul T x c hT k,
        map_smul, hT, smul_smul, pow_succ]

/-- 若非零向量 `x` 是 `T` 关于 `c` 的特征向量，且 `(T ^ k) x = 0`，则 `c = 0`。 -/
private lemma eq_zero_of_pow_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (x : V) (c : ℂ) (hT : T x = c • x) (hx : x ≠ 0)
    {k : ℕ} (hk : (T ^ k) x = 0) : c = 0 := by
  have h := pow_apply_of_apply_eq_smul T x c hT k
  rw [h] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_smul] at hk
    exact hx hk
  have hc : c ^ k = 0 := (smul_eq_zero.mp hk).resolve_right hx
  exact (pow_eq_zero_iff hk0).mp hc

/-- 若 `G` 有两个非零特征向量 `x, y` 分别对应不同特征值 `c₁ ≠ c₂`，则全空间 `⊤`
不可能是 `G` 的广义特征子空间。 -/
private lemma not_genEigenspace_top_of_two_eigenvectors
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G : Module.End ℂ V) (x y : V) (c₁ c₂ : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hGx : G x = c₁ • x) (hGy : G y = c₂ • y) (hc : c₁ ≠ c₂) :
    ¬ IsGeneralizedEigenspace G ⊤ := by
  rintro ⟨μ, hμ⟩
  have hxmem : x ∈ G.genEigenspace μ ⊤ := by
    rw [← hμ]
    exact Submodule.mem_top
  have hymem : y ∈ G.genEigenspace μ ⊤ := by
    rw [← hμ]
    exact Submodule.mem_top
  rw [Module.End.mem_genEigenspace_top] at hxmem hymem
  obtain ⟨k, hk⟩ := hxmem
  obtain ⟨l, hl⟩ := hymem
  rw [LinearMap.mem_ker] at hk hl
  have hTx : (G - μ • (1 : Module.End ℂ V)) x = (c₁ - μ) • x := by
    rw [LinearMap.sub_apply, hGx, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
  have hTy : (G - μ • (1 : Module.End ℂ V)) y = (c₂ - μ) • y := by
    rw [LinearMap.sub_apply, hGy, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
  have hc1 : c₁ - μ = 0 :=
    eq_zero_of_pow_apply_eq_zero (T := G - μ • (1 : Module.End ℂ V)) (x := x)
      (c := c₁ - μ) hTx hx hk
  have hc2 : c₂ - μ = 0 :=
    eq_zero_of_pow_apply_eq_zero (T := G - μ • (1 : Module.End ℂ V)) (x := y)
      (c := c₂ - μ) hTy hy hl
  have h1 : μ = c₁ := (sub_eq_zero.mp hc1).symm
  have h2 : μ = c₂ := (sub_eq_zero.mp hc2).symm
  exact hc (h1.symm.trans h2)

/-- 第 5-2 题：`W` 不一定是 `G` 的广义特征子空间。反例取
`V = ULift.{u} ℂ × ULift.{u} ℂ`、`A = 0`、`G(x, y) = (0, y)`、`W = ⊤`：
`Commute A G` 且 `W = A.genEigenspace 0 ⊤ = ⊤`，但 `W` 不是 `G` 的广义特征子空间。 -/
theorem p5_2 : p5_2_stmt.{u} := by
  intro h
  let G : Module.End ℂ (ULift.{u} ℂ × ULift.{u} ℂ) :=
    LinearMap.prod (0 : (ULift.{u} ℂ × ULift.{u} ℂ) →ₗ[ℂ] ULift.{u} ℂ)
      (LinearMap.snd ℂ (ULift.{u} ℂ) (ULift.{u} ℂ))
  have hcomm : Commute (0 : Module.End ℂ (ULift.{u} ℂ × ULift.{u} ℂ)) G := by
    change (0 : Module.End ℂ (ULift.{u} ℂ × ULift.{u} ℂ)) * G = G * 0
    simp
  have hA : IsGeneralizedEigenspace (0 : Module.End ℂ (ULift.{u} ℂ × ULift.{u} ℂ)) ⊤ := by
    refine ⟨0, ?_⟩
    symm
    rw [Submodule.eq_top_iff']
    intro z
    rw [Module.End.mem_genEigenspace_top]
    refine ⟨1, ?_⟩
    simp
  have hG : IsGeneralizedEigenspace G ⊤ :=
    h (ULift.{u} ℂ × ULift.{u} ℂ) 0 G hcomm ⊤ hA
  have hx : (ULift.up (1 : ℂ), (0 : ULift.{u} ℂ)) ≠ (0 : ULift.{u} ℂ × ULift.{u} ℂ) := by
    intro hx0
    exact one_ne_zero
      (congrArg (fun p : ULift.{u} ℂ × ULift.{u} ℂ => p.1.down) hx0)
  have hy : ((0 : ULift.{u} ℂ), ULift.up (1 : ℂ)) ≠ (0 : ULift.{u} ℂ × ULift.{u} ℂ) := by
    intro hy0
    exact one_ne_zero
      (congrArg (fun p : ULift.{u} ℂ × ULift.{u} ℂ => p.2.down) hy0)
  have hGx : G (ULift.up (1 : ℂ), (0 : ULift.{u} ℂ)) =
      (0 : ℂ) • (ULift.up (1 : ℂ), (0 : ULift.{u} ℂ)) := by
    simp [G]
  have hGy : G ((0 : ULift.{u} ℂ), ULift.up (1 : ℂ)) =
      (1 : ℂ) • ((0 : ULift.{u} ℂ), ULift.up (1 : ℂ)) := by
    simp [G]
  exact not_genEigenspace_top_of_two_eigenvectors G
    (ULift.up (1 : ℂ), (0 : ULift.{u} ℂ)) ((0 : ULift.{u} ℂ), ULift.up (1 : ℂ))
    0 1 hx hy hGx hGy zero_ne_one hG

end

end awesome_exams.ma111.midterm.y2020_spring.p5
