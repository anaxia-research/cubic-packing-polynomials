import Mathlib

/-!
# Finite arithmetic behind the fan exclusion (cubic packing polynomials)

* `quad_roots_card_le_two`: a quadratic with non-zero leading coefficient has at most
  two roots modulo a prime.
* `exists_residue_not_mem`: fewer than `p` residues miss some residue.
* `concentrated_bound`: the inequalities σ ≤ 1 and 1/p ≤ σₚ/p + E/I give σ - σₚ ≤ pE/I.
* `no_concentrated_line`: a positive term below pE/I for every large I is impossible.
-/

open Polynomial

theorem quad_roots_card_le_two (p : ℕ) [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => a * x ^ 2 + b * x + c = 0)).card ≤ 2 := by
  classical
  set f : (ZMod p)[X] := C a * X ^ 2 + C b * X + C c with hf
  have hdeg : f.natDegree = 2 := by
    rw [hf]; compute_degree!
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hsub : Finset.univ.filter (fun x : ZMod p => a * x ^ 2 + b * x + c = 0)
      ⊆ f.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, mem_roots hf0]
    simp [hf, hx]
  calc _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ = 2 := hdeg

theorem exists_residue_not_mem (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (hS : S.card < p) :
    ∃ k : ZMod p, k ∉ S := by
  classical
  by_contra h
  push_neg at h
  have : (Finset.univ : Finset (ZMod p)) ⊆ S := fun x _ => h x
  have := Finset.card_le_card this
  rw [Finset.card_univ, ZMod.card] at this
  omega

theorem concentrated_bound (σ σp p E I : ℝ) (hp : 0 < p) (hI : 0 < I)
    (h1 : σ ≤ 1) (h2 : 1 / p ≤ σp / p + E / I) : σ - σp ≤ p * E / I := by
  have h3 : 1 ≤ σp + p * E / I := by
    have := mul_le_mul_of_nonneg_left h2 hp.le
    have e1 : p * (1 / p) = 1 := by field_simp
    have e2 : p * (σp / p + E / I) = σp + p * E / I := by field_simp
    linarith
  linarith

theorem no_concentrated_line (g pE : ℝ) (hg : 0 < g)
    (h : ∀ I : ℕ, 1 ≤ I → g ≤ pE / I) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (pE / g)
  have hpE : 0 < pE := by
    have := h 1 le_rfl; simp at this; linarith
  have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
  have key := h (N + 1) (by omega)
  have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hpos] at key
  have : pE / g < (N + 1 : ℕ) := by push_cast; linarith
  rw [div_lt_iff₀ hg] at this
  linarith
