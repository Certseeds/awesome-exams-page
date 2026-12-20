module

public import awesome_exams.ma117.final.y2015_fall.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p9

@[expose] public section

/-!
# MA117 2015 秋 期末 第 9 题（附加题）

原题面：函数 $f(x)$ 在 $[0,2]$ 上二阶可导，且对任意的 $x\in[0,2]$，有
$|f(x)|\le1$ 和 $|f''(x)|\le1$。证明：对任意 $x\in[0,2]$，
$|f'(x)|\le2$ 成立。

本文件为**附加题**（题面标为“附加题”，对应学生成绩中的附加分；不使用 `p_bonus`
命名，而按题号使用目录 `p9` 与命题名 `p9_stmt`）。

命题为真。证明思路：对任意 $x\in[0,2]$，由 $|f''|\le1$ 及中值定理，
对 $t\in[0,2]$ 有 $|f'(t)-f'(x)|\le|t-x|$，故
$f'(t)\ge f'(x)-|t-x|$。于是
$$2\ge f(2)-f(0)=\int_0^2 f'(t)\,dt
  \ge 2f'(x)-\int_0^2|t-x|\,dt
  =2f'(x)-\frac{x^2+(2-x)^2}{2}.$$
因 $x\in[0,2]$ 时 $\dfrac{x^2+(2-x)^2}{2}\le2$，得 $f'(x)\le2$。
对 $-f$ 同样论证得 $f'(x)\ge-2$，故 $|f'(x)|\le2$。

形式化约定：
- 题面“在 $[0,2]$ 上二阶可导”按实分析标准含义用闭区间上的限制可导与导数
  `DifferentiableOn ℝ f (Set.Icc 0 2)` 与
  `DifferentiableOn ℝ (derivWithin f (Set.Icc 0 2)) (Set.Icc 0 2)` 表达
  （开区间内部为双侧导数，端点处为单侧导数，不要求 $f''$ 连续，也不对 $[0,2]$ 之外
  施加任何要求）；
- $|f(x)|\le1$ 写作 `∀ x ∈ Set.Icc 0 2, |f x| ≤ 1`；
- $|f''(x)|\le1$ 写作
  `∀ x ∈ Set.Icc 0 2, |derivWithin (derivWithin f (Set.Icc 0 2)) (Set.Icc 0 2) x| ≤ 1`；
- 结论为 `∀ x ∈ Set.Icc (0:ℝ) 2, |derivWithin f (Set.Icc 0 2) x| ≤ 2`；
- 题设整体打包为 `defs.lean` 中的谓词 `IsAdmissible9`。
-/

/-- 第 9 题（附加题）：若 $f:[0,2]\to\mathbb{R}$ 在 $[0,2]$ 上二阶可导，且对一切
$x\in[0,2]$ 有 $|f(x)|\le1$、$|f''(x)|\le1$，则对一切 $x\in[0,2]$ 有
$|f'(x)|\le2$。 -/
abbrev p9_stmt : Prop :=
  ∀ f : ℝ → ℝ, IsAdmissible9 f →
    ∀ x ∈ Set.Icc (0 : ℝ) 2, |derivWithin f (Set.Icc (0 : ℝ) 2) x| ≤ 2

end

end awesome_exams.ma117.final.y2015_fall.p9
