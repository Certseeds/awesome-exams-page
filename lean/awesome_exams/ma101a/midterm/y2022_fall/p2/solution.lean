module

public import awesome_exams.ma101a.midterm.y2022_fall.p2.statement
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p2

open Filter
open scoped Topology

public section

/-!
# 第 2 题解答

证明左极限 $\lim_{x \to 1^-} \frac{[4x]}{1+x} = \frac{3}{2}$，其中 $[4x] = \lfloor 4x \rfloor$
是向下取整函数。

证明路线：
1. 当 $x \in (3/4, 1)$ 时 $3 < 4x < 4$，故 $\lfloor 4x \rfloor = 3$（`Int.floor_eq_iff`）。
   而 $(3/4, 1)$ 是 $1$ 的左邻域（`Ioo_mem_nhdsLT`），所以沿滤子 `𝓝[<] 1`
   最终有 $\lfloor 4x \rfloor = 3$。
2. 于是被求极限的函数在 `𝓝[<] 1` 上最终等于 $x \mapsto 3/(1+x)$。
   由 $x \to 1$ 时 $1 + x \to 2 \ne 0$ 及 `Tendsto.div` 得 $3/(1+x) \to 3/2$。
3. 最后用 `Tendsto.congr'` 把极限从 $x \mapsto 3/(1+x)$ 换回原函数。
-/

/-- 当 $x \in (3/4, 1)$ 时，$\lfloor 4x \rfloor = 3$。 -/
private lemma floor_four_mul_eq_three {x : ℝ} (hx1 : 3 / 4 < x) (hx2 : x < 1) :
    Int.floor (4 * x) = 3 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- 沿左邻域 `𝓝[<] 1`，被求极限的函数最终等于 $x \mapsto \frac{3}{1+x}$。 -/
private lemma eventually_eq_three_div :
    (fun x : ℝ => ((Int.floor (4 * x) : ℤ) : ℝ) / (1 + x))
      =ᶠ[𝓝[<] (1 : ℝ)] (fun x : ℝ => (3 : ℝ) / (1 + x)) := by
  -- `(3/4, 1)` 是 `1` 的左邻域。
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with x hx
  obtain ⟨hx1, hx2⟩ := hx
  -- 在 `(3/4, 1)` 上取整值恒为 `3`。
  have h : Int.floor (4 * x) = 3 := floor_four_mul_eq_three hx1 hx2
  rw [h]
  norm_num

/-- 第 2 题：$\lim_{x \to 1^-} \frac{[4x]}{1+x} = \frac{3}{2}$。 -/
theorem p2 : p2_stmt := by
  -- 极限函数在左邻域上最终等于 $x \mapsto 3/(1+x)$。
  have hEq := eventually_eq_three_div
  -- 先证 $x \mapsto 3/(1+x)$ 沿 `𝓝[<] 1` 趋于 $3/2$：分子为常数 `3`，分母 `1+x → 2 ≠ 0`。
  have hbase : Tendsto (fun x : ℝ => (3 : ℝ) / (1 + x)) (𝓝[<] (1 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) + x) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) + 1)) :=
      tendsto_const_nhds.add hx
    have h2 : Tendsto (fun x : ℝ => (3 : ℝ) / (1 + x)) (𝓝[<] (1 : ℝ))
        (𝓝 ((3 : ℝ) / ((1 : ℝ) + 1))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    convert h2 using 1
    norm_num
  -- 由最终相等，把极限从 $x \mapsto 3/(1+x)$ 换回原函数。
  exact Tendsto.congr' hEq.symm hbase

end

end awesome_exams.ma101a.midterm.y2022_fall.p2
