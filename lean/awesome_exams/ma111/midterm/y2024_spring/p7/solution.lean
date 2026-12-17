module

public import awesome_exams.ma111.midterm.y2024_spring.p7.statement
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Algebra.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

universe u v

namespace awesome_exams.ma111.midterm.y2024_spring.p7

public section

/-!
# 2024 春 高等代数 II 期中 第 7 题：解答

依次证明：
- `p7_1`：由构造 $w = B(x,y) z - B(x,z) y$ 得 $B(x,w) = 0$，再用 reflexivity；
- `p7_2`：在 `p7_1` 中取 $z = x$，并用整环上的非零因子消去；
- `p7_3`：反证，若 $B(x+z,x+z) \neq 0$，则由 `p7_2` 得 $B(x+z,y) = B(y,x+z)$ 与
  $B(z,y) = B(y,z)$，相消即得 $B(x,y) = B(y,x)$ 矛盾，故 $B(x+z,x+z) = 0$；
- `p7_4`：反证，若既非对称也非交错，取 $B(x,y) \neq B(y,x)$ 与 $B(z,z) \neq 0$，
  一方面由 `p7_3` 得 $B(x+z,x+z) = 0$，另一方面由 `p7_1`、`p7_2` 算出
  $B(x,x) = 0$ 且 $B(x,z) = B(z,x) = 0$，从而 $B(x+z,x+z) = B(z,z) \neq 0$，矛盾。
-/

/-- 第 7-1 题：reflexive 双线性型满足
$B(x,y)\,B(z,x) = B(x,z)\,B(y,x)$。

取 $w = B(x,y) z - B(x,z) y$，由双线性得 $B(x,w) = 0$，故由 reflexivity 得
$B(w,x) = 0$；另一方面展开 $B(w,x) = B(x,y) B(z,x) - B(x,z) B(y,x)$。 -/
theorem p7_1 : p7_1_stmt.{u, v} := by
  intro K _ _ M _ _ B href x y z
  let w : M := B x y • z - B x z • y
  have hxw : B x w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    ring
  have hw : B w x = 0 := href x w hxw
  have hwx : B w x = B x y * B z x - B x z * B y x := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hwx] at hw
  exact sub_eq_zero.mp hw

/-- 第 7-2 题：若 `B` reflexive 且 $B(x,x) \neq 0$，则 $B(x,y) = B(y,x)$。

在 `p7_1` 中取 $z = x$ 得 $B(x,y) B(x,x) = B(x,x) B(y,x)$，再消去非零因子
$B(x,x)$。 -/
theorem p7_2 : p7_2_stmt.{u, v} := by
  intro K _ _ M _ _ B href x y hxx
  have h := p7_1 (K := K) (M := M) B href x y x
  rw [mul_comm (B x x) (B y x)] at h
  exact mul_right_cancel₀ hxx h

/-- 第 7-3 题：若 `B` reflexive、$B(x,y) \neq B(y,x)$、$B(z,z) \neq 0$，
则 $B(x+z, x+z) = 0$。

反证：若 $B(x+z, x+z) \neq 0$，则由 `p7_2` 得 $B(x+z, y) = B(y, x+z)$ 与
$B(z, y) = B(y, z)$；展开并消去 $B(z,y)$ 即得 $B(x,y) = B(y,x)$，矛盾。 -/
theorem p7_3 : p7_3_stmt.{u, v} := by
  intro K _ _ M _ _ B href x y z hne hzz
  by_contra hxz
  have hsym : B (x + z) y = B y (x + z) :=
    p7_2 (K := K) (M := M) B href (x + z) y hxz
  have hzy : B z y = B y z :=
    p7_2 (K := K) (M := M) B href z y hzz
  have h1 : B x y + B z y = B y x + B y z := by
    simpa [map_add] using hsym
  rw [hzy] at h1
  exact hne (add_right_cancel h1)

/-- 第 7-4 题（必要性）：reflexive 双线性型必为 symmetric 或 alternating。

反证：若 `B` 既非 symmetric 也非 alternating，则存在 $x, y$ 使
$B(x,y) \neq B(y,x)$，且存在 $z$ 使 $B(z,z) \neq 0$。由 `p7_3` 得
$B(x+z, x+z) = 0$；另一方面由 `p7_2` 得 $B(x,x) = 0$ 与 $B(z,-) = B(-,z)$，
再由 `p7_1` 消去非零因子得 $B(x,z) = 0$，从而
$B(x+z, x+z) = B(z,z) \neq 0$，矛盾。 -/
theorem p7_4 : p7_4_stmt.{u, v} := by
  intro K _ _ M _ _ B href
  by_cases hs : IsSymmetric B
  · exact Or.inl hs
  · by_cases ha : IsAlternating B
    · exact Or.inr ha
    · right
      intro z
      by_contra hz
      unfold IsSymmetric at hs
      rcases not_forall.mp hs with ⟨x, hs1⟩
      rcases not_forall.mp hs1 with ⟨y, hne⟩
      have hxz0 : B (x + z) (x + z) = 0 :=
        p7_3 (K := K) (M := M) B href x y z hne hz
      have hx0 : B x x = 0 := by
        by_contra h
        exact hne (p7_2 (K := K) (M := M) B href x y h)
      have hz_symm : ∀ w : M, B z w = B w z :=
        fun w => p7_2 (K := K) (M := M) B href z w hz
      have hxz : B x z = 0 := by
        have h7 := p7_1 (K := K) (M := M) B href x y z
        rw [hz_symm x] at h7
        by_contra hc
        have h' : B x y * B x z = B y x * B x z := by
          rw [h7, mul_comm (B x z) (B y x)]
        exact hne (mul_right_cancel₀ hc h')
      have heq : B (x + z) (x + z) = B z z := by
        simp [map_add, hx0, hxz, hz_symm x]
      rw [heq] at hxz0
      exact hz hxz0

/-- 第 7 题整题：`p7_1`、`p7_2`、`p7_3`、`p7_4` 的合取。 -/
theorem p7 : p7_stmt.{u, v} := ⟨p7_1, p7_2, p7_3, p7_4⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p7
