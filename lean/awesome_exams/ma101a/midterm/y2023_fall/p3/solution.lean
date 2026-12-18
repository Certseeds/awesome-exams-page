module

public import awesome_exams.ma101a.midterm.y2023_fall.p3.statement
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p3

open Filter
open scoped Topology

public section

/-- 第 3 题：若 $f:\mathbb{R}\to\mathbb{R}$ 连续且对一切实数 $x$ 有 $f(x)>x$，
则对任意实数 $a$，满足 $u_0=a$、$u_{n+1}=f(u_n)$ 的数列 $\{u_n\}$ 无上界。 -/
theorem p3 : p3_stmt := by
  intro f hf hf_gt a u _hu hrec hbdd
  -- 数列严格递增
  have hsucc : ∀ n : ℕ, u n < u (n + 1) := fun n => by
    rw [hrec n]
    exact hf_gt (u n)
  have hstrict : StrictMono u := strictMono_nat_of_lt_succ hsucc
  have hmono : Monotone u := hstrict.monotone
  -- 有上界的单调数列收敛到上确界
  have hlim : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  have hlim2 : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 (⨆ n, u n)) := by
    simpa [Function.comp_def] using hlim.comp (tendsto_add_atTop_nat 1)
  -- 由连续性，`f (u n)` 也收敛到 `f (⨆ n, u n)`
  have hfcont : Tendsto (fun n : ℕ => f (u n)) atTop (𝓝 (f (⨆ n, u n))) :=
    (hf.tendsto (⨆ n, u n)).comp hlim
  have hfcont' : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 (f (⨆ n, u n))) := by
    simpa [hrec] using hfcont
  -- 同一数列的两个极限相等，故上确界是 `f` 的不动点
  have heq : (⨆ n, u n) = f (⨆ n, u n) := tendsto_nhds_unique hlim2 hfcont'
  have hgt := hf_gt (⨆ n, u n)
  linarith

end

end awesome_exams.ma101a.midterm.y2023_fall.p3
