# Erdős Problem #655: general-position variant

**Theorem.** There are c > 0 and N such that every set X of n ≥ N points in the plane with at most two points of X at any one positive distance from each point of X, no three points collinear and no four concyclic, determines at least (1 + c)n/2 distinct distances.

This is the general-position variant of Erdős Problem #655 as stated in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (`erdos_655.variants.general_position`), the version the problem page names as presumably intended. The printed question, without the general-position condition, has a negative answer: the regular n-gon (Hunter).

## Paper

`paper/erdos-655-r4.pdf`: *Erdős Problem #655 in general position: distinct distances for planar point sets with at most two points on each pinned circle*, Max Guillabert and C. Camelo (University of Warwick), revision r4, 6 December 2026, 12 pages. Licence CC BY 4.0.

- The proofs are those of r3 (5 December 2026), which passed two independent reads.
- r4 adds the exact correspondence with Formal Conjectures, the state of the Lean 4 formalisation (main reduction, the Pham–Tran–Shen stability input and a sufficient conic distance bound are machine-checked; the Mansfield–Passant and Cardinal–Payne–Solomon inputs remain explicit hypotheses), a prior-work check (6 December 2026), credits and the use of AI by step.
- The proof uses Pham, Tran and Shen, arXiv:2612.00068, Cor. 1.3, together with results of Pach and de Zeeuw, Mansfield and Passant, and Cardinal, Payne and Solomon.

SHA-256 (r4 PDF): `e4feb5671e2bdd97d63cb1f9a3a5efcc00c6f4e3f709d74f015a3ba3083d3b0c`
SHA-256 (r4 source): `11befd03d0ddb14ce4af8233a7cbe9178b32336ae635acb0e00c8654dac1aaff`

Earlier revisions: r3 `paper/erdos-655.pdf` (5 December 2026), SHA-256 `98871dceb0431fc91a149ac3feb43ae6e2625b6b028e9860c10894b24bcebd5c`; draft of the same day `9aa85614467095d1a9e00497ae107e116be958c77243033c96d964c77377a09a`.
