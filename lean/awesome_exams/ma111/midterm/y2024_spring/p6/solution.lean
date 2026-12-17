module

public import awesome_exams.ma111.midterm.y2024_spring.p6.statement
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p6

public section

open scoped TensorProduct

/-!
# 2024 春 高等代数 II 期中 第 6 题：解答

- `p6_1`：证明题面给定的 $\Delta : k^4 \to k^4 \otimes_k k^4$
  （`delta K`）满足余结合性 `IsCoassoc (delta K)`。在基
  `basis4 K` 的四个向量上逐项展开 `delta`、`TensorProduct.map` 与
  `TensorProduct.assoc`，两边都化为同一组纯张量之和，用加法的交换结合律闭合。
- `p6_2`：证明有限自由模上的对偶命题
  `IsCommutativeConv Δ ↔ IsCocommutative Δ`。
  - `←`：若 `Δ` 是 twist 对称的，则对任意 $x \in M \otimes M$ 有
    $(f \otimes g)(\tau x) = (g \otimes f)(x)$（纯张量上由乘法交换律得到，
    再按张量积的加性延拓）；代入 $x = \Delta m$ 并用 $\tau(\Delta m) = \Delta m$
    即得 `conv Δ f g = conv Δ g f`。
  - `→`：若 `conv Δ` 对称，则对任意 $f, g \in M^*$ 有
    $f \otimes g$ 在 $\tau(\Delta m) - \Delta m$ 上取值为 $0$。利用有限基 $b$
    的张量积基 `b.tensorProduct b` 与坐标泛函 `b.coord` 分离元素：
    $b.\mathrm{tensorProduct}\ b$ 的每个坐标泛函 $(i, j)$ 正是
    $(b.\mathrm{coord}\ i \otimes b.\mathrm{coord}\ j)$，故
    $\tau(\Delta m) - \Delta m$ 的全部坐标为零，从而 $\tau(\Delta m) = \Delta m$。
-/

/-- 对任意 $x \in M \otimes M$ 与 $f, g \in M^*$，有
$(f \otimes g)(\tau x) = (g \otimes f)(x)$。由张量积的加性归纳证明：
纯张量 $a \otimes b$ 上左式为 $(f a)(g b)$，右式为 $(g b)(f a)$，由乘法交换律相等。 -/
private lemma mul'_map_comm_apply {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M]
    [Module K M] (f g : Module.Dual K M) (x : TensorProduct K M M) :
    (LinearMap.mul' K K) ((TensorProduct.map f g) (TensorProduct.comm K M M x))
      = (LinearMap.mul' K K) ((TensorProduct.map g f) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [TensorProduct.comm_tmul, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

/-- 对任意 $x \in M \otimes M$ 与 $f, g \in M^*$，有
$(g \otimes f)(x) = (f \otimes g)(\tau x)$（`mul'_map_comm_apply` 的对称形式）。 -/
private lemma conv_comm_apply {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    (f g : Module.Dual K M) (x : TensorProduct K M M) :
    ((LinearMap.mul' K K).comp (TensorProduct.map g f)) x
      = ((LinearMap.mul' K K).comp (TensorProduct.map f g)) (TensorProduct.comm K M M x) := by
  simpa [LinearMap.comp_apply] using (mul'_map_comm_apply f g x).symm

/-- 有限自由模 $M$（基为 $b$）的张量积基 `b.tensorProduct b` 的坐标泛函
$(i, j)$ 等于 $(b.\mathrm{coord}\ i \otimes b.\mathrm{coord}\ j)$。
在 `b.tensorProduct b` 的每个基向量 $b\,p_1 \otimes b\,p_2$ 上验证：
左边是 $\delta_{(i,j),(p_1,p_2)}$，右边是
$\delta_{i,p_1}\delta_{j,p_2}$，二者相等。 -/
private lemma tensorProduct_coord_eq {K : Type*} [CommRing K] {ι : Type*}
    {M : Type*} [AddCommGroup M] [Module K M] (b : Module.Basis ι K M) (i j : ι) :
    (b.tensorProduct b).coord (i, j) =
      (LinearMap.mul' K K).comp (TensorProduct.map (b.coord i) (b.coord j)) := by
  classical
  apply (b.tensorProduct b).ext
  intro p
  rcases p with ⟨p1, p2⟩
  simp only [Module.Basis.coord_apply, Module.Basis.tensorProduct_apply,
    TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h1 : p1 = i <;> by_cases h2 : p2 = j <;> simp [h1, h2]

/-- 分离引理：若 $y \in M \otimes M$ 满足对所有 $f, g \in M^*$ 都有
$(f \otimes g)(y) = 0$，则 $y = 0$。将 $y$ 按张量积基 `b.tensorProduct b` 展开，
取 $f = b.\mathrm{coord}\ i$、$g = b.\mathrm{coord}\ j$ 得到每个坐标
$(b.\mathrm{tensorProduct}\ b).\mathrm{repr}\ y\ (i,j) = 0$，故 $y = 0$。 -/
private lemma eq_zero_of_forall_dual_tmul_eq_zero {K : Type*} [CommRing K] {ι : Type*}
    {M : Type*} [AddCommGroup M] [Module K M]
    (b : Module.Basis ι K M) (y : TensorProduct K M M)
    (h : ∀ f g : Module.Dual K M,
      ((LinearMap.mul' K K).comp (TensorProduct.map f g)) y = 0) : y = 0 := by
  have hcoord : ∀ i j : ι, (b.tensorProduct b).repr y (i, j) = 0 := by
    intro i j
    rw [← Module.Basis.coord_apply, tensorProduct_coord_eq b i j]
    exact h (b.coord i) (b.coord j)
  have hrepr : (b.tensorProduct b).repr y = 0 := by
    ext p
    rcases p with ⟨i, j⟩
    exact hcoord i j
  exact (b.tensorProduct b).repr.injective (by simpa using hrepr)

/-- 第 6-1 题：给定 $\Delta$ 满足余结合性。在基 `basis4 K` 的四个向量上
展开两边（`fin_cases i`），两边都化为纯张量之和，用 `ac_rfl` 由加法的交换结合律
闭合。 -/
theorem p6_1.{u} : p6_1_stmt.{u} := by
  intro K _
  unfold IsCoassoc
  apply (basis4 K).ext
  intro i
  fin_cases i <;>
    simp [delta, TensorProduct.map_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul] <;> ac_rfl

/-- 第 6-2 题：`IsCommutativeConv Δ ↔ IsCocommutative Δ`。
- `←`：twist 对称给出 `conv` 的对称性（用 `mul'_map_comm_apply`）。
- `→`：`conv` 的对称性给出 $(f \otimes g)(\tau(\Delta m) - \Delta m) = 0$，
  由有限基分离引理 `eq_zero_of_forall_dual_tmul_eq_zero` 得
  $\tau(\Delta m) - \Delta m = 0$。 -/
theorem p6_2.{u, v, w} : p6_2_stmt.{u, v, w} := by
  intro K _ ι _ _ M _ _ b Δ
  constructor
  · intro hcomm m
    have hsep : ∀ f g : Module.Dual K M,
        ((LinearMap.mul' K K).comp (TensorProduct.map f g))
          (TensorProduct.comm K M M (Δ m) - Δ m) = 0 := by
      intro f g
      have h1 : ((LinearMap.mul' K K).comp (TensorProduct.map f g)) (Δ m)
          = ((LinearMap.mul' K K).comp (TensorProduct.map g f)) (Δ m) := by
        simpa [conv] using congrArg (fun φ : Module.Dual K M => φ m) (hcomm f g)
      rw [map_sub, ← conv_comm_apply f g (Δ m), h1, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_forall_dual_tmul_eq_zero b _ hsep)
  · intro hc f g
    apply LinearMap.ext
    intro m
    simp only [conv, LinearMap.comp_apply]
    rw [← mul'_map_comm_apply f g (Δ m), hc m]

/-- 第 6 题整题：6-1 与 6-2 的合取。 -/
theorem p6.{u, v, w} : p6_stmt.{u, v, w} := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p6
