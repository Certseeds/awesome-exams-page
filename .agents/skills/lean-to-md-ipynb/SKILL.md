---
name: lean-to-md-ipynb
description: 'Convert a verified Lean 4 problem unit (defs.lean, statement.lean, solution.lean under lean/awesome_exams/) into human-readable answer Markdown (*-答案.md) and JupyterLite-ready notebook cells (*.ipynb) in awesome-exams-page. Use when translating proven Lean propositions and proofs back into exam solutions, syncing existing answers/notebooks against Lean formalizations, or building SymPy/matplotlib examples for verified Lean theorems.'
argument-hint: 'Lean 题单元目录（如 lean/awesome_exams/ma107/final/y2020_fall/p3），以及对应的题面 md、答案 md、ipynb 路径（可指定仅同步 md 或 ipynb）'
user-invocable: true
disable-model-invocation: false
---

# Lean 4 To Answer Markdown And Notebook

将已通过编译且零 `sorry` 的单个 Lean 4 题单元（`defs.lean`、`statement.lean`、`solution.lean`）转化为面向读者的标准数学解答，同步落位到对应的 `*-答案.md` 与 `*.ipynb`。

## When to Use

- 已按 `md-to-lean` 完成某道题的形式化与无 `sorry` 证明，需要把结论与推导回写为 `*-答案.md` 与 `*.ipynb`。
- 仓库中已有 `*-答案.md` 或 `*.ipynb`，需要以已验证的 Lean 形式化为基准核校并做最小同步修正。
- 需要为抽象 Lean 定理在对应 `.ipynb` 中补写可交互的 SymPy / `matplotlib` 具体算例验证单元。

不适用：把 Markdown 题面形式化到 Lean 或编写 Lean 证明（那是 `md-to-lean`）；脱离 Lean 直接从题面+答案生成整份 notebook（那是 `math-md-to-sympy-notebook`）。

## Expected Inputs

- **Lean 题单元目录**：形如 `lean/awesome_exams/<course>/<midterm|final|quiz>/<term>/<problem>/`，至少包含 `statement.lean` 与 `solution.lean`（通常还有 `defs.lean`）。
- **对应试卷路径**：题面 `{filename}.md`（若未给出，由 `<course>/<midterm|final|quiz>/<term>` 定位）；**默认输出**为同目录下的 `{filename}-答案.md` 与 `{filename}.ipynb`（仅当用户明确指定只更新其中之一时才跳过另一份）。

## Core Principles

1. **前置编译与零 `sorry` 门禁**：必须同时读取 `defs.lean`（若有）、`statement.lean`、`solution.lean`，并确认 `cd lean && lake build <base>.solution` 通过、无 `sorry`/`admit`/自定义 `axiom`。未通过编译或含 `sorry` 的 Lean 单元禁止用于生成答案。
2. **单题单元粒度**：与 `md-to-lean` 保持一一对应（选择/填空/判断为单小题，证明/计算/解答为整大题），每次只回写当前题单元对应的答案段落与 notebook 单元，不顺手重做整张试卷。
3. **结论忠实 Lean，过程做人类数学意译（严禁直译 Tactic）**：
   - 最终结论、充要条件方向、边界条件以及 Lean 显式补齐的必要前提（如 `FiniteDimensional`、$\alpha \ne 0$、域特征限制）必须与 `statement.lean` 严格一致；
   - 证明过程提炼 `solution.lean` 的核心数学主干，写成标准教科书/阅卷风格，**禁止出现** `Sum.elim`、`Fintype.linearIndependent_iff`、`Submodule.add_eq_sup`、`omega` 等 Lean 工程术语；
   - 若 `solution.lean` 直接调用了 Mathlib 同级高阶定理（例如用 `Submodule.finrank_sup_add_finrank_inf_eq` 一行证出维数公式），在答案中**必须补全人类可读的标准数学推导**（如沿前一小问的基向量计数展开），绝不写“由库定理显然”。
4. **`ipynb` 按题型分流（不硬塞抽象证明进 SymPy）**：
   - **计算 / 讨论 / 求解题**：将 `defs.lean` 中的给定对象直接翻译为 SymPy 符号定义，复现并校验 `statement.lean` 中的精确结论，必要时配合 `display(Math(...))` 与 `matplotlib` 绘图；
   - **纯抽象证明题**（如任意域上的子空间/线性变换一般性定理）：完整证明放在答案 markdown 单元，code cell 构造一个**最小、低维的具体代表性算例**（如 $\mathbb{R}^3$ 中两个平面验证交线基扩充与维数公式）做数值/符号验证与必要可视化。
5. **最小侵入、文件级来源标注与纯净正文**：
   - 已有 `{filename}-答案.md` 或 `{filename}.ipynb` 对应题目时，先比对差异做最小增量修正，不破坏已有有效图像、`display(Math(...))` 或其他题目内容；
   - **文件级转换标注**：在 `{filename}-答案.md` 顶部与 `{filename}.ipynb` 顶部文件级说明区域写入一行 `> 自 lean 4 转换`（已有时保持一份不重复添加）；同时保留已有的文件级 `> [!WARNING]\n> 此文档未经人工review` 提示（不要因通过 Lean 验证而擅自删除，除非用户明确要求）；
   - 单题正文默认保持纯数学表述，不在各题推导中塞入 Lean 代码块或 tactic 术语（除非用户明确要求）。

## Skill Ecosystem Handoffs

本 skill 只负责“Lean 语义提取 -> 人类答案与算例设计 -> 一致性核对”，其余通用规范直接复用仓库现有规则与 skills（不重复抄写细节）：

- Markdown / LaTeX 12 条细则、不编辑 `README.md`、不改题目标题、不用脚本批量校对 -> 遵守根目录 `AGENTS.md`；
- Notebook 单元结构、Pyodide 兼容（`matplotlib` 图内仅用英文或 LaTeX、无本地 I/O）、Cell 自包含、`has-jupyter: true` -> 遵循 `math-md-to-sympy-notebook`；
- `.ipynb` 单元读写与结构校验 -> 走 `ipynb-mcp-edit`；
- 代码运行校验 -> 仓库根环境 `uv run python`（禁止系统 `python3` 或 `uv run --with`；绘图可设 `MPLBACKEND=Agg`）；
- 文件级清理输出与内核元数据 -> 走 `ipynb-kernel-clear`；
- 最终三方核对（题面 md / 答案 md / ipynb）-> 可衔接 `math-md-ipynb-review`。

## Procedure

### 1. Verify Lean Readiness Gate

1. 读取目标题单元的 `defs.lean`（若有）、`statement.lean`、`solution.lean` 与原题面 `XXX.md` 对应题段。
2. 确认 Lean 文件中不含 `sorry`、`admit`、自定义 `axiom`，并在 `lean/` 下编译确认通过：

   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean && lake build awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>.solution
   ```

3. 若编译失败或存在 `sorry`，立即停止并回报，不基于未完成证明生成答案。

### 2. Distill Human Proof And Example Plan

1. 对照 `defs.lean` 与 `statement.lean`，列出每小问的：
   - 精确前提与隐含补充条件（若原回忆版题面漏写而 Lean 中显式补充，准备在答案中简短括注）；
   - 最终结论与逻辑方向（`→` / `↔` / 精确值 / 充要条件）。
2. 阅读 `solution.lean`，剥离 tactic 与类型转换脚手架，抽出人类数学证明步骤；对其中一行调用 Mathlib 现成结论的小问，补全自足的考试级数学推导。
3. 规划 `.ipynb` 的代码验证方案：
   - 计算/讨论题 -> 对应 `defs.lean` 对象的 SymPy 符号校验（必要时加 `display(Math(...))` 与英文/LaTeX 绘图）；
   - 纯抽象证明题 -> 最小低维具体实例验证（及有帮助时的 2D/3D 英文/LaTeX 绘图）。

### 3. Write Or Minimally Sync `{filename}-答案.md`

1. 若 `{filename}-答案.md` 尚不存在，按仓库大题 `## 一` / 小题 `### x-y` 规范在题面同目录创建，并在文件顶部写上文件级标注 `> 自 lean 4 转换`（与按需的 `> [!WARNING]\n> 此文档未经人工review`）；若已存在，确认文件顶部已含 `> 自 lean 4 转换`（无则补充在文件顶部），并只读取/更新目标题段落，不要重写无关题目。
2. 对比现有答案（若有）与 Lean 提炼结果：
   - 若结论、前提或关键步骤有偏差，做最小修正；
   - 若原答案为空或明显残缺，写入完整清晰的数学解答。
3. 核对改动段落完全遵守 `AGENTS.md` 的 LaTeX 规范（不用 `\boldsymbol`、`\tag{}`、`\text{中文}`，`$$` 间不留空行等），且未改动题目标题、其他题目与 `README.md`。

### 4. Write Or Minimally Sync `{filename}.ipynb`

1. 默认同步同目录下的 `{filename}.ipynb`（仅在用户明确要求跳过时略过）：
   - 已有 `{filename}.ipynb` 时，先用 `ipynb-mcp-edit`（`notebook_get_outline` / `notebook_read_cell`）定位顶部文件级单元与目标题对应单元：确保顶部文件级区域已包含 `> 自 lean 4 转换`（不重复添加，且不删已有 `> [!WARNING]`），仅更新/补齐该题的题目（仅在缺失或明显损坏时）、代码、答案单元，不破坏已有有效图像或 `display(Math(...))`；
   - 尚无 `{filename}.ipynb` 时，按 `math-md-to-sympy-notebook` 规范在课程源目录新建，顶部包含文件级 `> 自 lean 4 转换`（及按需的 `> [!WARNING]`），并确认题面 `{filename}.md` frontmatter 含 `has-jupyter: true`。
2. 编写或更新代码单元时严格保证：
   - **自包含**（自带 `import` 与变量/符号定义，可单独运行）；
   - **Pyodide 兼容**（仅用标准库、`sympy`、`numpy`、`matplotlib`，图内标题/标签/图例只用英文或 LaTeX 数学式）；
   - 输出直接支撑紧邻的答案结论（复杂公式/矩阵使用 `from IPython.display import display, Math`）。

### 5. Validate, Clean, And Cross-Check

1. 用仓库根环境 `uv run python` 运行新增或修改的代码单元逻辑（含绘图时加 `MPLBACKEND=Agg`），确认零报错且输出结果与 `statement.lean`、`*-答案.md` 一致。
2. 若修改了 `.ipynb`，通过 `ipynb-mcp-edit` 的 `notebook_validate` 检查结构，并运行 `ipynb-kernel-clear`（`uv run python .vitepress/clean-ipynb.py <notebook>`）完成文件级输出与内核元数据清理。
3. 做一次终检比对：
   - `statement.lean` ↔ `*-答案.md`：前提、边界、结论严格一致，无 Lean 术语泄露；
   - `*-答案.md` ↔ `*.ipynb`：题号顺序、答案结论、代码验证三者一致，未改动 `jupyter/` 镜像与 `README.md`。

## Completion Checklist

- 已先核验 Lean 题单元无 `sorry`/`admit`/自定义 `axiom`，且 `cd lean && lake build <base>.solution` 通过。
- 本次仅同步单个 Lean 题单元对应的答案段落与 notebook 单元，未扩散到无关题目。
- 默认已同步同目录下的 `{filename}-答案.md` 与 `{filename}.ipynb`（仅当用户明确指定单目标时例外），且两份文件顶部均含文件级 `> 自 lean 4 转换` 标注（不重复添加）。
- `{filename}-答案.md` 结论与前提严格忠实于 `statement.lean`，证明过程为标准人类数学意译（无 Lean tactic/术语泄露，Mathlib 一键定理已补全推导），且符合 `AGENTS.md` 的 LaTeX 规范。
- `{filename}.ipynb` 已按题型区分处理（计算题符号校验 / 抽象证明题具体实例演示），代码单元自包含且兼容 Pyodide（`matplotlib` 无中文）。
- 已有有效图像、`display(Math(...))` 与文件级 `> [!WARNING]` 未经人工 review 提示未被误删。
- 新增/修改代码已通过 `uv run python` 验证，`.ipynb` 已通过 `ipynb-kernel-clear` 完成文件级清理。

## Example Requests

- 把已证完的 `lean/awesome_exams/ma107/final/y2020_fall/p3` 同步到 `MA107-高等代数I/MA107-2020秋-期末-答案.md` 和 `MA107-高等代数I/MA107-2020秋-期末.ipynb`。
- 根据 `lean/awesome_exams/ma107/midterm/y2025_fall/p1` 的 Lean 形式化与解答，核校并更新第 1 题的答案 markdown 与 SymPy 验证单元。
- 仅把 `lean/awesome_exams/ma102a/midterm/y2025_spring/p7` 转成第 7 题的答案 markdown（暂不改 ipynb）。
