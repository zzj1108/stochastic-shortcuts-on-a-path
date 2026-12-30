# Study 857 · 二步路重复与彼得森子图的局部障碍

[中文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf) · [Lean](P857.lean) · [Build](build.log) · [Checks](check.log) · [Page hashes](visual.log)

Zijia Zhang · 2026-12-30 · AI-assisted working paper, not peer reviewed.

在一条基边的网格中，p 为经过它的彼得森副本数。把每条边翻到另一条对角线上，再取原图最短路。U 数有至少两条二步路共用第一步的起点，E 数每个第一步超出一次的使用总数。

- **4p + U ≥ 65**。若 p 为零，重复起点还构成全支配集。
- **2p + E ≥ 1568**。等号的两类邻域见正文第6节。
- 五套指定标号中，每两条无不动点行匹配至少在三套中同时混合。只有同一次读取获得至少三票才判为二循环起点。

These are necessary conditions for a hypothetical degree-57 Moore graph. A positive unconditional lower bound on the total number of Petersen copies is still open in this work.

## Reproduction

Use Lean 4.19.0 (Linux x86_64 release, 6caaee842e94), Python 3.12, a POSIX shell and sha256sum. No Mathlib or network access is needed. From this directory run

```sh
sh replay.sh
```

This checks the manifest, compiles the Lean file and runs the independent Python checks in an empty temporary directory. Both text logs must match byte for byte. The 49 axiom reports are checked against a three-item whitelist. No skipped proofs, project axioms or native decision procedures are used.

For the optional page replay use PyMuPDF 1.26.6, fonttools 4.61.1 and the system DejaVu Sans, Sans Bold and Sans Mono fonts. Set DEJAVU to their directory if needed. The Chinese font is bundled with PyMuPDF. Fonts or rendering versions may affect page hashes.

```sh
PAGES=1 sh replay.sh
```

The 40 digests in visual.log are SHA-256 hashes of the RGB samples rendered at 144 dpi. SHA256SUMS covers the original PDFs at byte level. The archive is verified separately with proof.zip.sha256 from the repository directory.

## Proof boundary

| Lean declaration | Input and conclusion |
| --- | --- |
| Grid.domination | Given the grid operators in Grid, a binary total dominating set has at least 65 elements. The square identity, line actions and projection inequality are explicit inputs. |
| Cross.routes, balance, parity, covers | From a symmetric hollow second relation with the indicated margins, prove routing, the vacancy identity, the handshake obstruction and total domination. |
| Cross.chargeDistinct, chargeTotal | Derive the local inequalities in terms of direct mass, repeated starts and excess. |
| Record.globalBounds | Assuming 92,625 grids with total direct mass 60P, derive both global bounds. |
| Panels.onlyOne, common, hit | For the explicit code, prove the purity restriction, three common mixed labellings and the return test. The shift witnesses are individually checked by kernel reduction. |
| repeatAt, Readout.dichotomy, everywhere | With a duplicate-free enumeration, binary K and the row readout interface, extract two distinct targets and prove the local alternative at a neighbour of every cell. |

The construction from the host, identification of the actual flip, row and column facts, ten-vertex correspondence, direct multiplicity 60P, realization of Readout and the equality classification in Section 6 have paper proofs. The Lean file does not formalize the entire strong-regularity-to-subgraph chain. The Python tests evaluate the formulas independently on small hosts and on separately labelled auxiliary relations. Auxiliary relations are not claimed to be genuine diagonal flips.

## 复核说明

在解压目录运行 `sh replay.sh`。加入 `PAGES=1` 可重排两份 PDF 并比较全部页面像素摘要。Lean 从正文列出的网格与读取条件开始，核验范围见上表。由原图推出接口、每副本对应 60 条直达记录等步骤仍需审阅正文。辅助重标仅测试计数程序。
