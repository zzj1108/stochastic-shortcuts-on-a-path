# Study 885 · Matching across centres and extending blocks

[入口 · Overview](../../papers/885.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

**核验说明**　46 个 Lean 定理覆盖行链的周期限制、彼得森见证、五处闭合后的长周期、两端权重、整数矩及补全损失。原图到计数记录的构造仍有纸面证明。并未证明全图必有彼得森子图，也没有完成任何 57 度摩尔图。

## Statements and units

This AI-assisted working paper has not undergone peer review. Assume a Moore graph of degree 57 and diameter two. P counts Petersen copies by vertex set. For the first result suppose P = 0. Count grid edges with their base. Taking one endpoint as local, a grid edge has one local and one opposite period. U here counts just periods five and six, R counts periods at least seven, V = U + R. The shares L₃, L₄, L₅₆ and L₇ of long pentagon positions are defined in Section 3. L₇ includes all periods at least seven. N counts open hexagon states.

For a given base, a rectangle is the complete set of diagonal steps in a product of two cyclic orders. G counts the six sizes in Section 11 without reorientation multiplicity. D and S use different weights for these same rectangles.

| Size | 3×5 | 4×5 | 4×6 | 5×5 | 5×6 | 6×6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| D | 45 | 40 | 48 | 50 | 60 | 72 |
| S | 15 | 20 | 24 | 50 | 60 | 72 |

With hᵥ the number of period-at-least-seven positions opposite a period at least five, we get

    6N + hᵥ ≤ 2L₃ + 8L₄ + 15L₅₆ + D + 3R
    5X₄ ≤ 50L₅₆ + 5S + 11R
    10X₈ ≤ 95L₅₆ + 10S + 22R

In the minimum pentagon case L = 871,416,000, the first inequality gives R + 24G ≥ 968,240,000. This requires at least 40,343,334 rectangles when R vanishes. The block moment estimates in Sections 17–21 allow arbitrary P. They require at least 62,566 block crossings among the missing matching edges on the original 54 active branches of [Study 884](../884/EN.md). No claim is made that the partial construction extends to the host.

## Formal scope

[P885.lean](P885.lean) imports Std. The [build log](build.log) reports all 46 theorem dependencies. Each name in the table has prefix S885. The input structures are explicit. The source does not instantiate a single end-to-end theorem on a Moore graph.

| Sections | Lean entries | Paper inputs |
| --- | --- | --- |
| 2–6 | Track.Chain, Global.Core, Global.Census | [872](../872/EN.md), [882](../882/EN.md), [883](../883/EN.md) and [884](../884/EN.md) provide the matches, windows and earlier inequalities. The paper groups arrows by supported order and identifies two open ends per unpaired side. |
| 7–9 | Track.opposite, threeBound, longer, notAll, five, recover | The ten distinct vertices, parent edges and partial diagonal edges enter Frame. Lean gives the Petersen implication. Chain has distinct rows, prescribed steps and periods. The paper extracts the frames and identifies a return's horizontal order from a single arc. |
| 10–11 | Link.toPath, bound, Strip.charges, pool, ceil | Link.Input uses the minimum period and the three-return limit. Lean converts the list of actual opposing periods to count constraints. Distinct geometric rectangles and the reading multiplicities are identified in the text. |
| 12–16 | Global.coreBound, crossBound, minimal, floors, runCaps, pure, twoTurns | Core gives earlier incidence counts. Census supplies the strip decomposition and separate bounds on far and return charges. Runs supplies the word loss estimates. The distinct-start calculation is checked separately. |
| 17–22 | Blocks.second, moments, tangent, lower, six54, four54, six57, four57, torus, full, aligned, outside, cover | Lean double counts ordered meetings given a per-point sum. The paper derives that sum from common neighbours, groups vertices into three populations and instantiates the moments. The separate Blocks.Census takes their totals and moment identity. Arc uniqueness and the earlier lower bound on z are paper inputs. |

## Independent computation

[check.py](check.py) compares every axiom report with the declared theorem list, enumerates 950 period histograms, tests reverse words and recomputes the integer second moment bounds. The last high-period class is a representative for the allowed lengths. This enumeration checks inequalities on admissible counts, without asserting realizability. See [check.log](check.log).

[examples.py](examples.py) checks all 64 return masks on three rows and six columns, a seven-column detour and the rectangle types on partial grids. It rebuilds the active matching data from [the previous construction](../884/examples.py), recovering 108 rectangles of size four by six and 432 of size six by six at the specified bases. A separate 50-vertex graph is tested directly for the common-neighbour property and 2,100 moment identities. See [examples.log](examples.log).

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay885
cd replay885
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
