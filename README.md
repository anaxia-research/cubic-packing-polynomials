# Quadratic and cubic packing polynomials on lattice sectors: Lean formalization

This repository contains the Lean 4 / Mathlib formalization that accompanies the paper
*Quadratic and Cubic Packing Polynomials on Lattice Sectors* by Deep Bhattacharjee.

## Statement

A packing polynomial on a planar sector maps the lattice points of the sector bijectively onto
`{0, 1, 2, …}`.

* **Degree two.** No quadratic polynomial does this on a sector with an irrational edge (one or
  both edges irrational), nor on any sector of opening angle at least `π`. This answers Question 4
  of Brandt and Gjaldbæk (Integers 25 (2025) A81) in degree two.
* **Degree three.** No cubic polynomial does this on any sector, except possibly when an edge has
  a cubic irrational slope and the polynomial is a cubic form vanishing along that edge plus a
  linear form negative along it. In particular no sector with rational edges (such as the first
  quadrant) and no sector of angle greater than `π` carries one.

## What is formalized

### Degree two (`SectorPacking`)

| Result in the paper | Lean theorem | Content |
|---|---|---|
| Theorem 3.1 (Gjaldbæk), symmetry | `SectorPacking.P_symm`, `conj_orth`, `conj_norm`, `centre_line_symm` | on the line through the centre, `P(q + ρ) = P(q − ρ)` for `ρ = J H u`, and `ρᵀHρ = det H · uᵀHu` |
| Lemma 5.1 (row form) | `SectorPacking.row_form` | if `P₂ = λ/2 (ux + vy)²`, then `P(ke + tw)` is `λ/2 k²` plus an affine function of `(k, t)` |
| Lemma 6.1 (successor identity) | `SectorPacking.successor_of_partition` | in a tiling of `ℕ₀` by blocks with eventually increasing endpoints, the next block starts where the previous one ends |
| Proposition 6.2 and Section 7 | `SectorPacking.tiling_forces_rational` | the successor identities force `θ₂ − θ₁ = d` and `θ₁ ∈ ℚ` |

### Degree three (`CubicPacking`)

| Step in the paper | Lean theorem | Content |
|---|---|---|
| Proposition 13.1, roots mod `p` | `quad_roots_card_le_two` | a quadratic with non-zero leading coefficient has at most two roots in `ZMod p` |
| Proposition 13.1, choice of residue | `exists_residue_not_mem` | fewer than `p` residues miss a residue |
| Proposition 13.1, inequality (15) | `concentrated_bound` | `σ ≤ 1` and `1/p ≤ σₚ/p + E/I` give `σ − σₚ ≤ pE/I` |
| Proposition 13.1, conclusion | `no_concentrated_line` | a fixed positive term cannot stay below `pE/I` for every `I` |
| Section 13, block count | `ap_block_card` | a block of `d·q` consecutive integers holds exactly `q` members of each class mod `d` |
| Section 13, covering | `disjoint_cover` | disjoint subsets whose sizes add up to the size of the block cover it |

The integrality lemmas and the lattice-point counts are proved in the paper.

## Axioms

`SectorPacking/Axioms.lean` and `CubicPacking/Axioms.lean` print the axioms of every main theorem;
all depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.24.0`, Mathlib `v4.24.0`.

## Authors

Deep Bhattacharjee.
