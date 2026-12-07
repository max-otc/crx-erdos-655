# Erdős Problem #655: general-position variant

**Theorem.** There is c > 0 such that, for every large n, every set X of n points in the plane in which no circle centred at a point of X contains three other points of X, no three points are collinear and no four lie on a circle, determines at least (1 + c)n/2 distinct distances.

| Problem | What we proved | What the problem asks |
|---|---|---|
| [Erdős #655](https://www.erdosproblems.com/655) | The general-position variant, `erdos_655.variants.general_position` in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/655.lean): complete Lean 4 proof, no hypotheses, and the paper below. | The printed question has no general-position condition. Its answer is no: the regular n-gon (Hunter). The problem page names general position as the presumably intended reading. The paper treats both readings. |

## Lean 4 proof

Lean 4.35.0, Mathlib `56a0058`. 53 modules under `Erdos655/`, about 25,000 lines.

- `Challenge.lean`: the Formal Conjectures definitions and statement, copied over Mathlib alone. The attribute line is omitted.
- `Solution.lean`: `Erdos655.erdos_655.variants.general_position`, proved by `Erdos655.erdos_655_general_position` (`Erdos655/Final.lean`).
- The outside results used by the proof are proved in this development: Pham–Tran–Shen, Cor. 1.3 (`Erdos655/PTS`); Pach–de Zeeuw at degree 2 (`Erdos655/PdZ`); the Guth–Katz bound on rich lines and Cardinal–Payne–Solomon (`Erdos655/CPS`); Rudnev's point–plane bound over ℂ, through a bipartite Guth–Katz bound and de Zeeuw's reduction (`Erdos655.hypRudnevC`). This route replaces the Mansfield–Passant input of revisions r1–r4.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `comparator.json` and `formalization.yaml`: the Palomar submission files.

Build: `lake exe cache get && lake build`.

### Checks, 7 December 2026

| Check | Verdict |
|---|---|
| A: statement against Formal Conjectures main `28503fd`, axioms, hazards, non-vacuity | MATCHES |
| B: fresh build, pp.all statement diff against Formal Conjectures (empty), axioms, kernel replay (lean4checker on every module; nanoda, an independent kernel) | MATCHES |
| Package build of this tree: Challenge and Solution elaborate the theorem and its definitions identically | PASS |

## Paper

`paper/erdos-655-r5.pdf`: *Erdős Problem #655 in general position: distinct distances for planar point sets with at most two points on each pinned circle*, Max Guillabert and C. Camelo (University of Warwick), revision r5, 7 December 2026, 19 pages. Licence CC BY 4.0.

- r5 replaces the Mansfield–Passant input by the MP-lite route (Section 5): the rich-planes lemma takes the near-polygon hypothesis and follows from Rudnev's point–plane bound over ℂ. It records the complete Lean proof.
- The proof uses Pham, Tran and Shen, arXiv:2612.00068, Cor. 1.3, with results of Pach and de Zeeuw, Rudnev, de Zeeuw, Guth and Katz, Cardinal, Payne and Solomon, Elekes and Sharir, and Petridis, Roche-Newton, Rudnev and Warren. Section 8 lists every credit.

SHA-256 (r5 PDF): `8ff71f97c3e71e7c8ccbd15475368943c481fdaff829dcc51f5849d1c4c4cac2`
SHA-256 (r5 source): `1bf803e204ed0bbd9bf7b3ed08e226bd3b3dd8be5ebe667f29230ad4ec2358dc`

Earlier revisions: r4 `paper/erdos-655-r4.pdf` (6 December 2026), SHA-256 `e4feb5671e2bdd97d63cb1f9a3a5efcc00c6f4e3f709d74f015a3ba3083d3b0c`, source `11befd03d0ddb14ce4af8233a7cbe9178b32336ae635acb0e00c8654dac1aaff`; r3 `paper/erdos-655.pdf` (5 December 2026), SHA-256 `98871dceb0431fc91a149ac3feb43ae6e2625b6b028e9860c10894b24bcebd5c`; draft of the same day `9aa85614467095d1a9e00497ae107e116be958c77243033c96d964c77377a09a`.

## Use of AI

The proof, the paper drafts and the Lean code were found and written by AI systems (Claude, Anthropic; Gemini, Google) in a research process run by [CRX](https://crxfx.com). No human referee has reviewed the Lean development.

## Licence

Lean code: Apache-2.0 (`LICENSE`); the definitions in `Challenge.lean` and `Erdos655/Defs.lean` come from Formal Conjectures (Apache-2.0). Paper: CC BY 4.0.
