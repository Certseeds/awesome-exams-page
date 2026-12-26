module

public import awesome_exams.ma212.midterm.y2021_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_4

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-4

原题面：设 $F_1(x),F_2(x)$ 是一维分布函数，常数 $a,b>0$。
若 $aF_1(x)+bF_2(x)$ 也是分布函数，则常数 $a,b$ 满足的条件为
$\underline{\quad\quad\quad}$。

独立核算与答案：分布函数在 $x\to+\infty$ 时趋于 $1$。
若 $G=aF_1+bF_2$ 为分布函数，则
$$1=\lim_{x\to+\infty}G(x)=a\lim_{x\to+\infty}F_1(x)
+b\lim_{x\to+\infty}F_2(x)=a+b.$$
故填 $a+b=1$。
-/

/-- 填空题 2-4：若 $a,b>0$ 且 $aF_1+bF_2$ 仍为分布函数，则 $a+b=1$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (F1 F2 : ℝ → ℝ) (a b : ℝ), 0 < a → 0 < b →
    IsCDF24 F1 → IsCDF24 F2 →
    IsCDF24 (fun x : ℝ => a * F1 x + b * F2 x) →
    a + b = 1

end

end awesome_exams.ma212.midterm.y2021_spring.p2_4
