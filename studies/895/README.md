# Study 895 · Nineteen endpoints and distinct receivers

[入口 · Overview](../../papers/895.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Replay archive](proof.zip) · [Digest](proof.zip.sha256)

## Scope

Assume a hypothetical Petersen-free degree-57 Moore graph of diameter two. Use the six based rectangle types of [Study 887](../887/EN.md). The partner graph joins intersecting rectangles if their row sets differ and their column sets differ. At one middle z the sending rectangle owns zp. The receiving partner contains p and avoids z. Both rectangles must belong to the indicated original core. Membership in the lower core does not imply membership in the higher one.

| Core | Local threshold on Dₑ | Consequence at a common middle | Bases under D ≥ 28C |
| --- | ---: | --- | ---: |
| 18 | 87,624 | Nineteen different endpoints matched to nineteen different receivers | ≥110 |
| 19 | 87,702 | At least thirteen such matches. Below nineteen, one receiver has five or more endpoints and at least eight mixed pairs | ≥64 |

The two middles can differ. The weighted area Dₑ sums 45, 40, 48, 50, 60 and 72 for the six types in paper order. Globally C = 290,472,000 counts based cells. The area hypothesis follows in the minimum pentagon regime with R = 0 by [Study 886](../886/EN.md) §13 and Study 887 §§19–20. The local thresholds stand without that global input.

At the qualifying 19-core middle let s be the endpoint matching number and b₂ the maximum number of distinct receivers when an endpoint can be used twice. Let A₅ count receivers with five or more contacts, and let T₀ sum mixed endpoint pairs within receivers, counting separately by receiver. Then

- 4s + 2A₅ ≥ 73.
- 24s + T₀ ≥ 440.
- 4b₂ + T₀ ≥ 146.

In particular T₀ = 0 forces at least 37 distinct receivers with endpoint capacity two. The paper also bounds the number of external middles with six contacts in a fixed 6 by 6 receiver by six. Neither a single saturation nor a single qualifying middle establishes an embedding of the whole graph.

Each base meeting the first threshold supports the 19 endpoint assignments in its 18-core and four further disjoint stars in its 19-core. Together these use 193 distinct rectangles. The second selection of 193 uses only the 19-core and requires T₀ = 0 at a qualifying 19-core middle. The four stars have not been ruled out. No general positive Petersen count follows.

## Verification map

[Lean source](P895.lean) · [Axiom reports](build.log) · [Independent checker](check.py) · [Check log](check.log)

The file imports Std and reports on 71 theorems. It formalizes the implications from explicit combinatorial data. The reduction from the Moore graph to those data is in the text. It does not give an end-to-end proof from the graph axioms.

1. Geometry.mixed gives short-path exclusion from girth and ownership. Geometry.threeFree handles the two derangements left in type 66. The grid, unique ownership, transposition bound and slot counts in §§2–8 are geometric inputs. Each sender contributes at most two endpoints.
2. The two cuts, indexed by 0 and 1, correspond to core levels 18 and 19. Flow.weights checks the sender and receiver denominator bounds. Flow.triple checks the length-sensitive correction using one physical assignment per axis on three objects. Flow.Ends supplies the assignment counts in these coordinates. Flow.accounted expresses the gross-minus-loss bound proved in §§9–10 by reindexing on a cell. Flow.marks checks the quotas and Flow.lower sums the correction. W = 26,771,144,400 clears the link denominators.
3. As in [Study 894](../894/EN.md), core pair demand vanishes. Sum.Pair supplies distance profiles and step lower bounds. Geometry.matrix and Sum.rawPair justify the finite pair tests. Sum.Data supplies the incidence identities and the capacity bound including the reserved core slots. Sum.master uses the peeling bound and the worst type per class. The manuscript constructs these data from actual meetings. Price discovery used linear optimization. Replay needs only the integer certificates.
4. Flow.Site records a simple endpoint graph, owner projection and the load, support and degree bounds. Flow.supported expresses the unit receiver bound at level 18 and the quarter per record bound at level 19. These follow in the text from the receiver dimensions, weights and distinct axes. Bip.dual proves bipartite matching and cover duality. Flow.withFee removes duplicates on the right of a cover. Flow.twiceMass and twiceLeft treat endpoint copies coded by 2p and 2p+1. Flow.standard19 and doubled19 bound matchings and lists of distinct receiver labels. Enlarging to all receivers and taking maximum matchings gives the paper's inequalities. Flow.actual uses the disjointness of same-owner pairs. The count by receiver and the physical interpretation of copied endpoints are in §§17–19.
5. Flow.Ledger supplies the record and refund identities. Flow.atBase18 and atBase19 derive the matching statements from the area thresholds. Flow.dense18, dense19, spread and alternatives verify numerical implications. Six.antipodes checks the normalized cyclic restrictions. Six.repeated and limits use the pair capacities of §20. Stars.avoid and reserve37 use the selection inputs of [Study 892](../892/EN.md) §§19–20. The original peeling order, geometric pair pools and conversion from matchings to reserved vertices are justified in the paper.
6. The independent checker reconstructs margins, cycle alignments, endpoint capacities and 324 quotas by exact arithmetic. It checks 231,984 meetings, 27,216 cell inequalities, 37 labelled assignment patterns at a triple and 27 reservation counts. It enumerates possible five- and six-contact placements and checks both matching conventions on all 4,096 three-by-four bipartite graphs.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay895
cd replay895
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
