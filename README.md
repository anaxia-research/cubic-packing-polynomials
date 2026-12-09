# Cubic packing polynomials on lattice sectors: Lean formalization

This repository contains the Lean 4 / Mathlib formalization that accompanies the paper
*Cubic Packing Polynomials on Lattice Sectors* by Deep Bhattacharjee.

## Statement

A packing polynomial on a planar sector maps the lattice points of the sector bijectively onto
`{0, 1, 2, …}`. The paper proves that no cubic polynomial does this on any sector, except possibly
when an edge has a cubic irrational slope `t` and the polynomial is a cubic form vanishing along
that edge plus a linear form that is negative along it. In particular no sector with rational
edges (such as the first quadrant) and no sector of angle greater than `π` carries a cubic packing
polynomial.

## What is formalized

| Step in the paper | Lean theorem | Content |
|---|---|---|
| Proposition 6.1, roots mod `p` | `quad_roots_card_le_two` | a quadratic with non-zero leading coefficient has at most two roots in `ZMod p` |
| Proposition 6.1, choice of residue | `exists_residue_not_mem` | fewer than `p` residues miss a residue |
| Proposition 6.1, inequality (7) | `concentrated_bound` | `σ ≤ 1` and `1/p ≤ σₚ/p + E/I` give `σ − σₚ ≤ pE/I` |
| Proposition 6.1, conclusion | `no_concentrated_line` | a fixed positive term cannot stay below `pE/I` for every `I` |
| End of the proof, block count | `ap_block_card` | a block of `d·q` consecutive integers holds exactly `q` members of each class mod `d` |
| End of the proof, covering | `disjoint_cover` | disjoint subsets whose sizes add up to the size of the block cover it |

The lattice-point counts (Sections 3–5) are proved in the paper.

## Axioms

`CubicPacking/Axioms.lean` prints the axioms of every theorem; all depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.24.0`, Mathlib `v4.24.0`.

## Authors

Deep Bhattacharjee.
