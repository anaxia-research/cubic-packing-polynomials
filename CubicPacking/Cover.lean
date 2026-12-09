import Mathlib

/-!
# Disjoint arithmetic progressions with ∑ L/d = L cover every block

`ap_block_card`: a block of `d*q` consecutive integers contains exactly `q` members of
each residue class mod `d`.
`disjoint_cover`: pairwise disjoint subsets of a finite set whose sizes add up to its size
cover it.
-/

open Finset

theorem ap_block_card (M d q v : ℕ) (hd : 0 < d) :
    #{x ∈ Ico M (M + d * q) | x ≡ v [MOD d]} = q := by
  have h := Nat.Ico_filter_modEq_card M (M + d * q) hd v
  have e : ((M + d * q : ℕ) - (v : ℚ)) / (d : ℚ) = ((M : ℚ) - v) / d + (q : ℤ) := by
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast; field_simp; ring
  rw [e, Int.ceil_add_intCast] at h
  have h2 : ((#{x ∈ Ico M (M + d * q) | x ≡ v [MOD d]} : ℕ) : ℤ) = (q : ℤ) := by
    rw [h]; simp
  exact_mod_cast h2

theorem disjoint_cover {ι α : Type*} [DecidableEq α] (s : Finset ι) (B : Finset α)
    (A : ι → Finset α) (hsub : ∀ i ∈ s, A i ⊆ B)
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hsum : ∑ i ∈ s, (A i).card = B.card) :
    ∀ x ∈ B, ∃ i ∈ s, x ∈ A i := by
  have hU : s.biUnion A ⊆ B := biUnion_subset.mpr hsub
  have hcard : (s.biUnion A).card = B.card := by rw [card_biUnion hdisj, hsum]
  have heq : s.biUnion A = B := eq_of_subset_of_card_le hU (by omega)
  intro x hx
  rw [← heq, mem_biUnion] at hx
  exact hx
