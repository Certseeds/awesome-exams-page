module

public import awesome_exams.ma111.final.y2024_spring.p7.defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p7

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 7 题：命题

题面：`M` 为代数闭域 `k` 上有限 `k`-模，`g := End(M)`；`x = x_s + x_n` 为
Jordan–Chevalley 分解；`ad x : g → g` 为 `y ↦ [x,y] = xy - yx`。本文件将四个小问
写成 `p7_1_stmt` 至 `p7_4_stmt`，整题 `p7_stmt` 为四者合取：

- `p7_1_stmt`：对任意 `x ∈ g`，`ad x` 是线性的，即存在线性变换
  `L : g →ₗ[K] g` 使 `L y = x * y - y * x` 对所有 `y` 成立；
- `p7_2_stmt`：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，
  `ad s` 在 `End(g)` 中 semisimple；
- `p7_3_stmt`：对任意 `x` 及其分解 `x = s + n`，`ad n` 在 `End(g)` 中 nilpotent；
- `p7_4_stmt`：对任意 `x` 及其分解 `x = s + n`，`[ad s, ad n] = 0`，等价地
  `ad s` 与 `ad n` 交换（`Commute (ad s) (ad n)` 在 `End(g)` 中）。

Jordan–Chevalley 分解的存在唯一性由 `s,n` 满足 `IsJC x s n` 的任意性捕获
（Mathlib `Module.End.exists_isNilpotent_isSemisimple` 与
`Module.End.isNilpotent_isSemisimple_unique`）；`s x_s`、`n x_n`。
-/

/-- 第 7-1 题：对任意 `x ∈ g = End(M)`，`ad x : y ↦ x * y - y * x` 是线性的，
即存在线性映射 `L : g →ₗ[K] g` 使 `L y = x * y - y * x` 对所有 `y` 成立。 -/
abbrev p7_1_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (x : Module.End K M),
    ∃ L : Module.End K M →ₗ[K] Module.End K M,
      ∀ y : Module.End K M, L y = x * y - y * x

/-- 第 7-2 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`
（`IsJC x s n`：`s` semisimple、`n` nilpotent、交换），`ad s` 在
`End(g)` 中 semisimple。 -/
abbrev p7_2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [IsAlgClosed K] (x s n : Module.End K M),
    IsJC x s n → Module.End.IsSemisimple (ad s)

/-- 第 7-3 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，
`ad n` 在 `End(g)` 中 nilpotent。 -/
abbrev p7_3_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [IsAlgClosed K] (x s n : Module.End K M),
    IsJC x s n → IsNilpotent (ad n)

/-- 第 7-4 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，
`[ad s, ad n] = 0` 于 `End(g)`，即 `ad s` 与 `ad n` 交换：
`Commute (ad s) (ad n)`。 -/
abbrev p7_4_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [IsAlgClosed K] (x s n : Module.End K M),
    IsJC x s n → Commute (ad s) (ad n)

/-- 第 7 题整题：`7-1` 至 `7-4` 的合取。 -/
abbrev p7_stmt.{u, v} : Prop :=
  p7_1_stmt.{u, v} ∧ p7_2_stmt.{u, v} ∧ p7_3_stmt.{u, v} ∧ p7_4_stmt.{u, v}

end

end awesome_exams.ma111.final.y2024_spring.p7
