module

public import awesome_exams.ma111.midterm.y2024_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p7

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 7 题：命题

题面：设 $k$ 为整环，$M$ 为 $k$-模，$B : M \to M \to k$ 为双线性型；
`IsReflexive B`、`IsSymmetric B`、`IsAlternating B` 见 `defs.lean`
（其中 alternating 采用标准定义 $\forall x,\ B(x,x) = 0$）。
题目目标是证明：$B$ 是 reflexive 当且仅当 $B$ 是 symmetric 或 alternating。
其中充分性（symmetric 或 alternating $\Rightarrow$ reflexive）题面说明不必证明，
故本文件只形式化必要性方向，并按题面依次给出：

- `p7_1_stmt`（7-1）：假设 `B` reflexive，对任意 `x y z : M`，
  $B(x,y)B(z,x) = B(x,z)B(y,x)$。
- `p7_2_stmt`（7-2）：假设 `B` reflexive，对任意 `x y : M`，
  若 $B(x,x) \neq 0$ 则 $B(x,y) = B(y,x)$。
- `p7_3_stmt`（7-3）：假设 `B` reflexive，对任意 `x y z : M`，
  若 $B(x,y) \neq B(y,x)$ 且 $B(z,z) \neq 0$，则
  $B(x+z, x+z) = 0$。
- `p7_4_stmt`（7-4）：假设 `B` reflexive，则 `B` 是 symmetric 或 alternating，
  即 `IsSymmetric B ∨ IsAlternating B`。
- `p7_stmt`：以上四个命题的合取。

## 数学裁决 / 题面修正说明（需反向门禁与主代理复核）

1. **alternating 的定义**：题面 “alternating if $B(x,y) = 0$ for all $x \in M$”
   行文不完整；本形式化采用标准定义 `IsAlternating B := ∀ x, B x x = 0`。
   若按字面读作恒零型，则 7-4 不成立：取 $k = \mathbb{Z}$、
   $M = \mathbb{Z}^2$、$B((x_1,x_2),(y_1,y_2)) = x_1 y_2 - x_2 y_1$，
   则 $B$ 是 reflexive 的（且满足标准 alternating），但既不是 symmetric
   （$B((1,0),(0,1)) = 1 \neq -1 = B((0,1),(1,0))$），也不是恒零型，
   故 `IsReflexive B → IsSymmetric B ∨ IsAlternating B` 在恒零型读法下
   不成立。因此必须采用标准定义。

2. **7-3 与 7-4 的反证结构**：题面 7-3（若 $B(x,y) \neq B(y,x)$ 且 $B(z,z) \neq 0$，
   则 $B(x+z, x+z) = 0$）可直接由 7-2 反证得到：若 $B(x+z, x+z) \neq 0$，则由 7-2 得
   $B(x+z, y) = B(y, x+z)$ 且 $B(z, y) = B(y, z)$，相消即得 $B(x,y) = B(y,x)$ 矛盾。
   随后 7-4 再由 7-1 与 7-2 算出 $B(x+z, x+z) = B(z,z) \neq 0$，与 7-3 的 $= 0$ 矛盾。

3. **7-4 题面文字**：Markdown 中 7-4 写着 “Prove that if $B$ is either symmetric
   or alternating”，句子不完整；结合题目总目标 “$B$ is reflexive if and only
   if $B$ is either symmetric or alternating” 与 “prove the necessity”，
   7-4 的意图是必要性：假设 $B$ reflexive，证明 $B$ 是 symmetric 或
   alternating。本文件形式化为 `IsReflexive B → IsSymmetric B ∨ IsAlternating B`；
   充分性按题面要求不证、不形式化。

4. 所有命题对任意交换环 $K$（带 `[IsDomain K]`）、任意 $K$-模 $M$
   （不要求有限维）成立；`K` 与 `M` 可处于不同宇宙 `u`、`v`。
-/

/-- 第 7-1 题：设 `K` 为整环、`M` 为 `K`-模、`B : M → M → K` 为双线性型且
`B` 是 reflexive 的，则对任意 `x y z : M` 有
$B(x,y)\,B(z,x) = B(x,z)\,B(y,x)$。 -/
abbrev p7_1_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] [IsDomain K] (M : Type v) [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M),
    IsReflexive B → ∀ x y z : M, B x y * B z x = B x z * B y x

/-- 第 7-2 题：设 `B` 是 reflexive 的；对任意 `x y : M`，若 $B(x,x) \neq 0$
则 $B(x,y) = B(y,x)$。 -/
abbrev p7_2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] [IsDomain K] (M : Type v) [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M),
    IsReflexive B → ∀ x y : M, B x x ≠ 0 → B x y = B y x

/-- 第 7-3 题：设 `B` 是 reflexive 的；对任意 `x y z : M`，
若 $B(x,y) \neq B(y,x)$ 且 $B(z,z) \neq 0$，则 $B(x+z, x+z) = 0$。 -/
abbrev p7_3_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] [IsDomain K] (M : Type v) [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M),
    IsReflexive B → ∀ x y z : M, B x y ≠ B y x → B z z ≠ 0 →
      B (x + z) (x + z) = 0

/-- 第 7-4 题（必要性）：设 `B` 是 reflexive 的，则 `B` 是 symmetric 或
alternating，即 `IsSymmetric B ∨ IsAlternating B`。

题面 7-4 的英文 “Prove that if $B$ is either symmetric or alternating”
行文不完整；结合题目总目标与 “prove the necessity”，这里按必要性方向
形式化；充分性按题面要求不证、不形式化。 -/
abbrev p7_4_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] [IsDomain K] (M : Type v) [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M),
    IsReflexive B → IsSymmetric B ∨ IsAlternating B

/-- 第 7 题整题（7-1 ~ 7-4 均成立）：`p7_1_stmt`、`p7_2_stmt`、`p7_3_stmt`
与 `p7_4_stmt` 的合取。 -/
abbrev p7_stmt.{u, v} : Prop :=
  p7_1_stmt.{u, v} ∧ p7_2_stmt.{u, v} ∧ p7_3_stmt.{u, v} ∧ p7_4_stmt.{u, v}

end

end awesome_exams.ma111.midterm.y2024_spring.p7
