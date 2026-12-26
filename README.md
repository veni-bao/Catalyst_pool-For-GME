# XY 催化剂池与三方纠缠激活
核心问题是在工程上为了实现三方纠缠激活，如何优化库存数量M与调度方式(概率分布)，以平衡存储成本(纠缠资源)与交付成功率、以及交付态关联(输出关联)。
每轮到达一条带标签的 Bell 边。三方只把 BC 边存入池，收到 AB 边时可取出一对，交付连接三方的纯态。研究的问题是，在池的无条件边缘精确恢复时，有限存储能够同时支持多高的成功率、多小的输出关联和多低的资源损失。

## 从这里读起

| 资料 | 适合回答的问题 |
|---|---|
| [16 节学术报告](docs/XY催化激活_学术报告.md) | 从两槽例子读到量子下界、库存优化与工程成本 |
| [文献新颖性分析](docs/reviews/文献新颖性分析.md) | 哪些结果已有直接先例？哪些定理组合值得进一步查新？ |
| [工程可行性分析](docs/reviews/工程可行性分析.md) | 有噪声时，哪些实验结果足以否决交付物与末池的独立性？ |
| [文献与小组原稿清单](references/README.md) | 原始资料的位置、公开论文入口与版本核对 |

**当前判断**　单格激活有直接先例。优先核查的研究主张是指定资源模型中的匹配下界、完整与二元交付的最优值分离、选择性清除成本，以及多轮参照态的差别。工程分析表明，存储年龄可以通过交付态的质量暴露库存，理想标签数据不足以认证含噪全态的解耦。两份评审分别列明了检索边界与硬件假设。

### 分项推导与演示

- [均匀储存器与多轮指标复算](docs/notes/XY均匀储存器_审阅与补充推导.md) · [两条边与库存演示](docs/demos/XY直观演示.html)
- [最优库存与调度](docs/notes/XY库存分布与成功率的最优权衡.md) · [交互计算器](docs/demos/XY库存权衡.html)
- [选择性重置与存储成本](docs/notes/XY小容量存储与选择性重置.md) · [容量和损失计算器](docs/demos/XY小容量与重置成本.html)
- [一般量子池下界](docs/notes/催化剂池_多轮解耦与量子下界.md) · [严格催化边界及候选搜索](docs/notes/GME严格催化_研究结论通俗报告.md)

打开 HTML 演示请使用浏览器。主报告的五幅图保存在 `docs/figures/`。本机另有可离线阅读的 `docs/XY催化激活_学术报告.html`，从 Git 检出后可按下文重建。

## 复现

在仓库根目录运行命令。只执行下列第一组检查需要 Python 标准库。本次核对采用 Python 3.14 与 Lean 4.36.0。

~~~powershell
python scripts/verify_pool.py
python scripts/verify_xy_uniform.py
python scripts/hardware_sensitivity.py
~~~

安装数值、绘图和早期严格催化回归测试的依赖，再运行交叉验证。绘图需微软雅黑、思源黑体、Noto Sans CJK SC 等任一受支持的中文字体。Lean 通过 elan 读取根目录的 `lean-toolchain`。

~~~powershell
python -m pip install -r requirements.txt
python scripts/xy_frontier.py --check
python scripts/xy_resource.py --check --csv
python scripts/hardware_sensitivity.py --csv
python scripts/xy_report_figures.py
python scripts/strict/test_local_channel_feasibility.py
lake build
~~~

- [容量对照](data/xy_capacity.csv)和[丢弃预算](data/xy_cost.csv)由 [xy_resource.py](scripts/xy_resource.py) 生成。表中 tight 表示上下界在二分精度内吻合，bounds 仅给区间，no_discard 表示无需丢弃。不可行组合不写入成本表。
- [等待与噪声扫描](data/hardware_sensitivity.csv)由 [hardware_sensitivity.py](scripts/hardware_sensitivity.py) 生成。gamma 是每轮双端合计可见度保留因子，measured_TV 是指定测量对全态关联给出的下界。数据来自理想调度和假设的退极化模型。
- [Lean 入口](lean/QuantumCatalysis.lean) 汇总 9 个模块，核验标量界、分支消去、概率递推及矩阵算术。物理假设、量子信道和完整随机过程的论证仍须阅读正文。
- `scripts/strict/` 保留早期严格催化问题的候选搜索和回归测试。混态目标的可选长时间搜索使用 `python -u scripts/strict/random_local_channel_search.py`。数值搜索未命中不能作为不可行性证明。

### 重建离线阅读版

需要 Node.js 与 npm。构建器把公式字体和插图内嵌在 HTML 中。补充材料仍由相对链接访问，请保留目录结构。

~~~powershell
npm ci --prefix tools --ignore-scripts
npm run build --prefix tools
~~~

## 版本管理

跟踪 Markdown、轻量插图、交互演示、CSV、Python、Lean 及构建配置。原始 PDF、独立阅读版、压缩包、临时计算结果、依赖和编译缓存由 [.gitignore](.gitignore) 排除。初始提交按每个文件不超过 512 KiB 核查，后续提交可在暂存后用 `python tools/check_repository.py` 检查文件大小与文档链接。
