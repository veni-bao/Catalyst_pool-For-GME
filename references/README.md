# 原始资料清单

本机原件按来源存放，PDF 不进入版本库。可使用下列公开入口定位论文，或核对随项目保留的本地文件。

| 来源 | 本地文件 |
|---|---|
| [Donnadieu 等，Catalytic Activation of Genuine Multipartite Entanglement and Nonlocality，v1](https://arxiv.org/abs/2609.18570v1) | `papers/2609.18570v1.pdf` |
| [Bavaresco 等，Catalytic Activation of Bell Nonlocality，PRL 135, 220203](https://arxiv.org/abs/2504.02042) | `papers/PRL135-220203_2025_Catalytic_Activation_of_Bell_Nonlocality_arXiv-2504.02042.pdf` |
| [Yamasaki 等，Activation of genuine multipartite entanglement，Quantum 6, 695](https://quantum-journal.org/papers/q-2022-04-25-695/) | `papers/q-2022-04-25-695.pdf` |
| 小组六页原稿 · [推导审阅及原表复算](../docs/notes/XY均匀储存器_审阅与补充推导.md) | `team/XY均匀储存器的GME催化激活与多轮信息泄露.pdf` |

在此目录下可用 PowerShell 检查四份本地原件的 SHA-256。记录只用于辨识本次整理时的本地版本。

~~~powershell
Get-FileHash -Algorithm SHA256 -Path papers/*.pdf,team/*.pdf
~~~

| 文件 | SHA-256 |
|---|---|
| 2609.18570v1 | `130179F5C873225DAFBF21A56731410C6C2362721A7F0C6F5DB1ADBAFD9C69BF` |
| PRL 135, 220203 | `74A4DBAF6D9AE57C93859973ECB51EBE97EE2594474EA4B7B02C0B3E815CD4AA` |
| Quantum 6, 695 | `62B66E73332766844911CBB2248EEF656277A4E2AF1893DB99F0CF19C094E999` |
| 小组六页原稿 | `448C96ABE0A4DD9873C29AC0FACF0040FFF250589A6DAC7719B27E7CB8075FF3` |

其他文献及详细定位见[新颖性分析](../docs/reviews/文献新颖性分析.md)及[工程可行性分析](../docs/reviews/工程可行性分析.md)。
