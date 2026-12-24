module

public import awesome_exams.ma212.final.y2019_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_2

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-2

原题面：在区间 $[0,1]$ 中随机取两个数 $X,Y$，则
$P(|X-Y|<\frac12)=\underline{\quad\quad\quad}$
(A) $\frac34$；(B) $\frac12$；(C) $\frac14$；(D) $\frac13$。

独立计算与答案：**（A）$\frac34$**。

$(X,Y)$ 在单位正方形 $[0,1]^2$ 上均匀分布，所求概率为区域
$$D=\{(x,y)\in[0,1]^2: |x-y|<1/2\}$$
的面积（单位正方形总面积为 $1$）。对立区域为两个直角三角形：
- $x-y\ge 1/2$：顶点 $(1/2,0),(1,0),(1,1/2)$，面积
  $\frac12\cdot\frac12\cdot\frac12=\frac18$；
- $y-x\ge 1/2$：对称，面积也为 $\frac18$。

故
$$P(|X-Y|<1/2)=1-\frac18-\frac18=\frac34.$$
（也可直接积分：$\int_0^1\int_{\max(0,y-1/2)}^{\min(1,y+1/2)}dx\,dy=\frac34$。）
正确选项为 (A)。

形式化命题 `p1_2_stmt` 断言 `probDiffGap = 3/4`。
-/

/-- 第 1-2 题：$P(|X-Y|<1/2)=\frac34$（对应选项 (A)）。 -/
abbrev p1_2_stmt : Prop :=
  probDiffGap = 3 / 4

end

end awesome_exams.ma212.final.y2019_spring.p1_2
