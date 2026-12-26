module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p5

@[expose] public section

/-- 有限维内积空间上的正规算子：`T T† = T† T`。 -/
def IsNormalOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (T : E →ₗ[K] E) : Prop :=
  T * T.adjoint = T.adjoint * T

/-- 线性算子 `T` 是等距（保范）：`∀ x, ‖T x‖ = ‖x‖`。 -/
def IsIsometryOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (T : E →ₗ[K] E) : Prop :=
  ∀ x : E, ‖T x‖ = ‖x‖

/-- 无限维复 Hilbert 空间 `ℓ²(ℕ, ℂ)`。 -/
abbrev l2Seq : Type := lp (fun _ : ℕ => ℂ) 2

/-- 完备内积空间上连续线性算子的正规性：`T ∘ T† = T† ∘ T`。 -/
def IsNormalContinuousOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [CompleteSpace E] (T : E →L[K] E) : Prop :=
  T.comp T.adjoint = T.adjoint.comp T

lemma rightShift_mem (x : l2Seq) :
    Memℓp (fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hx : Summable (fun k : ℕ => ‖x k‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp x.2
  rw [← summable_nat_add_iff 1]
  simpa using hx

/-- `ℓ²(ℕ, ℂ)` 上的单侧右移线性等距算子：`(S x) 0 = 0`，`(S x) (n + 1) = x n`。 -/
noncomputable def rightShiftₗᵢ : l2Seq →ₗᵢ[ℂ] l2Seq where
  toFun x := ⟨fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k, rightShift_mem x⟩
  map_add' x y := by
    ext n
    cases n
    · change (0 : ℂ) = 0 + 0; simp
    · change x _ + y _ = x _ + y _; rfl
  map_smul' c x := by
    ext n
    cases n <;> simp
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    have hs : Summable (fun n : ℕ =>
        ‖(match n with | 0 => (0 : ℂ) | k + 1 => x k)‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff hp).mp (rightShift_mem x)
    have hfun : (fun n : ℕ =>
        ‖((⟨fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k,
          rightShift_mem x⟩ : l2Seq) n)‖ ^ (2 : ENNReal).toReal) =
        fun n : ℕ => ‖(match n with | 0 => (0 : ℂ) | k + 1 => x k)‖ ^ (2 : ENNReal).toReal := rfl
    change (∑' n : ℕ, ‖((⟨fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k,
      rightShift_mem x⟩ : l2Seq) n)‖ ^ (2 : ENNReal).toReal) = _
    rw [hfun, hs.tsum_eq_zero_add]
    simp

/-- `ℓ²(ℕ, ℂ)` 上的单侧右移连续线性算子：`(S x) 0 = 0`，`(S x) (n + 1) = x n`。 -/
noncomputable def rightShift : l2Seq →L[ℂ] l2Seq :=
  rightShiftₗᵢ.toContinuousLinearMap

end

end awesome_exams.ma103.final.y2021_fall.p5
