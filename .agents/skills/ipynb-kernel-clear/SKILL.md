---
name: ipynb-kernel-clear
description: 'Clean Jupyter Notebook (.ipynb) files in awesome-exams-page by running the repository script .vitepress/clean-ipynb.py. Use when the user asks to clean, clear or reset notebook outputs, kernel metadata or execution counts before commit, or when a notebook still carries local kernel paths or stale outputs.'
argument-hint: '要清理的 notebook 路径（相对 awesome-exams-page，形如 CS203-数据结构与算法分析/xxx.ipynb；可多个）'
user-invocable: true
disable-model-invocation: false
---

# Clean Notebook Kernels And Outputs

本仓库清理 `.ipynb` 一律直接运行仓库脚本 `.vitepress/clean-ipynb.py`，不要为此调用 jupyter MCP，也不要手工改 notebook JSON。

## When to Use

- 用户要求“清理 / 清除 / 重置”notebook 的内核信息、输出或执行计数时。
- 提交 `.ipynb` 之前，或发现 notebook 带有本机内核/venv 路径、`widgets` 元数据、残留输出时。
- 用 `ipynb-mcp-edit` 或 `math-md-to-sympy-notebook` 生成/编辑 notebook 后，需要统一清掉执行痕迹时。

## Script Facts

- 脚本：`.vitepress/clean-ipynb.py`，在仓库根目录运行。
- 命令：`uv run python .vitepress/clean-ipynb.py <notebook...>`。
- 清理范围（只处理 code 单元与顶层 `metadata`）：
  - code 单元：`execution_count` 置为 `null`，`outputs` 置为 `[]`。
  - `metadata.kernelspec` 与 `metadata.widgets` 整段删除。
  - `metadata.language_info` 只保留 `name`，其余字段删除。
  - 其他 metadata、markdown 单元和正文内容不动；仅在有改动时写回，统一为 `indent=1`、`ensure_ascii=False` 的 JSON。
- 入参只认仓库内存在的 `.ipynb` 文件路径；目录或无效路径会被静默忽略。全部入参都无效时，脚本仍以 0 退出并报 `args-empty`。
- 不传路径时，脚本解析 stdin 的 hook 输入；stdin 为空时回退到 `git status` 的已修改/未跟踪 notebook。这不是全仓库扫描，环境里没有 `git` 时无参数模式会报错；手动清理一律显式传路径。
- stdout 是 hook 风格的 JSON（`continue` / `systemMessage`），stderr 是 `[clean-reviewed-ipynb]` 日志；单个 notebook 处理失败不会改变退出码，必须检查 `失败` / `处理失败`。
- `.github/hooks/clean-ipynb.json` 的 Stop hook 复用同一脚本；是否触发取决于运行环境，需要清理时仍显式执行命令。

## Procedure

### 1. Collect Target Paths

1. 用户指定 notebook：直接使用其相对路径（带课程子目录）。
2. 用户指定目录：先用 `find` / glob 展开为目标目录下的 `.ipynb` 文件；脚本不接受目录参数。
3. 用户要求清理整个仓库：枚举仓库根课程源目录下的 `.ipynb` 与 `jupyter/editor.ipynb`，排除 `jupyter/` 下由构建脚本复制的课程镜像（`jupyter/<课程>/...`，见 `jupyter/.gitignore`）与 `.venv/`、`node_modules/`、`.vitepress/` 等目录。可直接用：

   ```bash
   find . -maxdepth 4 -name '*.ipynb' \
     -not -path './jupyter/*' \
     -not -path './.vitepress/*' \
     -not -path './.venv/*' \
     -not -path './node_modules/*' | sort
   ```
   （若需同时包含编辑器模板，再额外传入 `jupyter/editor.ipynb`。）
4. 路径必须存在；不存在或拼错的路径会被静默忽略。

### 2. Run the Script

在仓库根目录一次性传入全部目标路径：

```bash
uv run python .vitepress/clean-ipynb.py \
  "CS203-数据结构与算法分析/CS203-2016秋-期末.ipynb" \
  "CS203-数据结构与算法分析/CS203-2016秋-期中.ipynb"
```

只清理单个 notebook 时同样执行：

```bash
uv run python .vitepress/clean-ipynb.py "CS109-计算机编程/CS109-2023春-期末.ipynb"
```

### 3. Verify

1. 读 stderr 的 `[clean-reviewed-ipynb]` 日志和 stdout 的 `systemMessage`，确认目标数以及 `已清理` / `无需修改`；出现 `处理失败` 或 `失败:` 时先修复文件再重跑。
2. 抽查结果：批量清理时以 stderr/stdout 日志无失败为主要依据，抽查 1 个被改动的目标 notebook 的尾部或 metadata（不必把多个大 `.ipynb` 全部全文读回）确认：
   - code 单元 `execution_count` 为 `null`、`outputs` 为 `[]`；
   - `metadata` 中没有 `kernelspec` 和 `widgets`；
   - `metadata.language_info` 存在时只含 `name`；
   - 文件仍是有效 JSON，markdown 单元内容未变。
3. 不要为了清理而重写 notebook 正文或 markdown 单元。

## Repository Constraints

- 遵守仓库根目录 `AGENTS.md` 中的红线（不编辑 `README.md`、不用脚本校对题面/答案内容；本脚本只做文件级 notebook 元数据与执行痕迹清理）。
- 不手工维护 `jupyter/` 下由构建脚本生成的课程镜像；只清理仓库根课程源目录中的 notebook。
- 文件级清理统一走本 skill 的脚本，不要用 jupyter MCP 替代（MCP 不会删 `kernelspec`/`widgets`/`language_info`）。
- 清理后不要把 kernel 元数据手工补回；`metadata.kernelspec` 应保持删除状态。

## Completion Checklist

- 所有目标 `.ipynb` 路径都存在且为文件。
- 已在仓库根目录执行 `uv run python .vitepress/clean-ipynb.py <paths...>`。
- 输出中没有 `处理失败` / `失败:`；`systemMessage` 中的目标数与预期一致。
- 抽查确认无输出、`execution_count` 为 `null`、`kernelspec` / `widgets` 已删除、`language_info` 仅保留 `name`。
- 未改动 markdown 正文、`README.md` 或 `jupyter/` 镜像。

## Example Requests

- “把 CS203 文件夹里所有 notebook 的输出和内核信息清掉。”
- “提交前帮我清理这本 notebook：`CS109-计算机编程/CS109-2023春-期末.ipynb`。”
- “检查并清理所有课程源目录里带执行痕迹的 ipynb。”
