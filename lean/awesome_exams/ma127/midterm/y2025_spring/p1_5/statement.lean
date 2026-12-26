module

public import awesome_exams.ma127.midterm.y2025_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_5

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-5

原题面：已知级数 $\sum_{n=1}^{\infty}(-1)^n\sqrt{n+2025}\sin\frac1{n^\alpha}$
绝对收敛，级数 $\sum_{n=1}^{\infty}\frac{(-1)^n}{n^{2-\alpha}}$
条件收敛，则 $\alpha$ 的取值范围是
(A) $0<\alpha<\frac12$；(B) $\frac12<\alpha<1$；
(C) $1<\alpha<\frac32$；(D) $\frac32<\alpha<2$。

答案：**(D) $\frac32<\alpha<2$**（无答案文件，主代理演算核定）。
第一级数绝对收敛要求 $\sqrt{n+2025}\cdot n^{-\alpha}\sim n^{1/2-\alpha}$
可和，即 $\alpha>\frac32$；第二级数条件收敛要求
$0<2-\alpha\le1$，即 $1\le\alpha<2$；合并得 $\frac32<\alpha<2$。

形式化约定：
- `term15a`,`term15b` 见 `defs.lean`（下标已用 $n+1$ 平移）；
- 命题以蕴含形式表述：若第一级数绝对收敛、第二级数按通常部分和
  语义收敛但不绝对收敛，则 $\frac32<\alpha<2$；
- 第二级数“条件收敛”拆成 `Summable ... (SummationFilter.conditional ℕ)`
  与 `¬ Summable (fun n => |term15b α n|)` 两个假设。
-/

/-- 第 1-5 题（正确选项 D）：若两级数分别绝对收敛与条件收敛，
则 $\frac32<\alpha<2$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ α : ℝ,
    Summable (fun n : ℕ => |term15a α n|) →
      Summable (fun n : ℕ => term15b α n) (SummationFilter.conditional ℕ) →
        ¬ Summable (fun n : ℕ => |term15b α n|) →
          3 / 2 < α ∧ α < 2

end

end awesome_exams.ma127.midterm.y2025_spring.p1_5
