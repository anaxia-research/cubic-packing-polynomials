import Mathlib

/-!
# Sections 6 and 7: the tiling argument

* `successor_of_partition` — Lemma 6.1: consecutive blocks of a tiling abut.
* `slope_zero`, `window` — the two steps of Proposition 6.2.
* `telescope` — the last step of Section 7.
* `tiling_forces_rational` — Proposition 6.2 and Theorem A in the row model:
  the successor identity forces `θ₂ - θ₁ = d` and the rationality of `θ₁`.
-/

namespace SectorPacking

open Finset

/-- **Lemma 6.1.** In a tiling of `ℕ₀` by blocks `[σ k, τ k)`, `k ∈ S`, whose endpoints are
eventually increasing, the block after `k` starts where block `k` ends. -/
theorem successor_of_partition (S : Set ℕ) (σ τ : ℕ → ℤ)
    (hcover : ∀ m : ℤ, 0 ≤ m → ∃ k ∈ S, σ k ≤ m ∧ m < τ k)
    (hdisj : ∀ k ∈ S, ∀ j ∈ S, ∀ m : ℤ, σ k ≤ m → m < τ k → σ j ≤ m → m < τ j → k = j)
    (k₁ : ℕ) (hσ : ∀ i j, k₁ ≤ i → i < j → σ i < σ j)
    (hτ : ∀ i j, k₁ ≤ i → i < j → τ i < τ j)
    (k : ℕ) (hk : k ∈ S) (hk₁ : k₁ ≤ k) (hlow : ∀ j < k₁, τ j < τ k) (hτk : 0 ≤ τ k)
    (kp : ℕ) (hkp : kp ∈ S) (hlt : k < kp) (hnext : ∀ j ∈ S, k < j → kp ≤ j)
    (hne : σ kp < τ kp) : σ kp = τ k := by
  obtain ⟨j, hjS, hj1, hj2⟩ := hcover (τ k) hτk
  have hσk : σ k < σ kp := hσ k kp hk₁ hlt
  -- `j` is not `≤ k`
  have hjk : k < j := by
    by_contra h
    push_neg at h
    rcases lt_or_eq_of_le h with h | rfl
    · by_cases hj : j < k₁
      · exact absurd (hlow j hj) (by omega)
      · exact absurd (hτ j k (by omega) h) (by omega)
    · omega
  have hkpj : kp ≤ j := hnext j hjS hjk
  -- if `σ kp < τ k` then `σ kp` lies in both blocks
  have key : ¬ σ kp < τ k := by
    intro h
    exact absurd (hdisj k hk kp hkp (σ kp) hσk.le h le_rfl hne) (by omega)
  rcases lt_or_eq_of_le hkpj with h | rfl
  · exact absurd (lt_of_lt_of_le (hσ kp j (by omega) h) hj1) key
  · omega

/-- A real number `c` with `|c k|` bounded for all large `k` is zero. -/
theorem slope_zero (c κ : ℝ) (N : ℕ) (h : ∀ k : ℕ, N ≤ k → |c * k| ≤ κ) : c = 0 := by
  by_contra hc
  have hpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨k, hk⟩ := exists_nat_gt ((|κ| + 1) / |c| + N)
  have hkN : N ≤ k := by
    have : (N : ℝ) < k := by
      have : 0 ≤ (|κ| + 1) / |c| := by positivity
      linarith
    exact_mod_cast this.le
  have h1 := h k hkN
  rw [abs_mul, Nat.abs_cast] at h1
  have h2 : (|κ| + 1) / |c| < k := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  rw [div_lt_iff₀ hpos] at h2
  have := le_abs_self κ
  nlinarith

/-- **Window lemma.** If `b` residue classes eventually form arithmetic progressions of a
common difference `g` and partition the large integers, then `g = b`. -/
theorem window (cls : ℕ → ℕ) (b g K : ℕ) (hg : 0 < g) (hlt : ∀ k, cls k < b)
    (hper : ∀ k, K ≤ k → cls (k + g) = cls k)
    (hgap : ∀ k, K ≤ k → ∀ j, 0 < j → j < g → cls (k + j) ≠ cls k)
    (hocc : ∀ r < b, ∃ k, K ≤ k ∧ cls k = r) : g = b := by
  classical
  have hinj : Set.InjOn (fun j => cls (K + j)) (↑(range g) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hgap (K + i) (by omega) (j - i) (by omega) (by omega)
      rw [show K + i + (j - i) = K + j by omega]
      exact hij.symm
    · apply hgap (K + j) (by omega) (i - j) (by omega) (by omega)
      rw [show K + j + (i - j) = K + i by omega]
      exact hij
  have himg : (range g).image (fun j => cls (K + j)) = range b := by
    ext r
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact hlt _
    · intro hr
      have hex : ∃ k, K ≤ k ∧ cls k = r := hocc r hr
      obtain ⟨hmK, hmr⟩ := Nat.find_spec hex
      refine ⟨Nat.find hex - K, ?_, ?_⟩
      · by_contra hge
        push_neg at hge
        have hmin := Nat.find_min hex (show Nat.find hex - g < Nat.find hex by omega)
        apply hmin
        refine ⟨by omega, ?_⟩
        have := hper (Nat.find hex - g) (by omega)
        rw [show Nat.find hex - g + g = Nat.find hex by omega] at this
        rw [← this]
        exact hmr
      · rw [show K + (Nat.find hex - K) = Nat.find hex by omega]
        exact hmr
  have := card_image_of_injOn hinj
  rw [himg, card_range, card_range] at this
  exact this.symm

/-- **Telescoping.** If `⌊x + (n+1) α⌋ = ⌊x + n α⌋ + γ` for every `n`, then `α = γ`. -/
theorem telescope (x α γ : ℝ)
    (h : ∀ n : ℕ, (⌊x + (n + 1) * α⌋ : ℝ) = ⌊x + n * α⌋ + γ) : α = γ := by
  have hind : ∀ n : ℕ, (⌊x + n * α⌋ : ℝ) = ⌊x⌋ + n * γ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h n
      push_cast at this ⊢
      rw [this, ih]
      ring
  have hz : α - γ = 0 := by
    apply slope_zero (α - γ) 2 0
    intro k _
    have hf1 := Int.floor_le (x + k * α)
    have hf2 := Int.lt_floor_add_one (x + k * α)
    have hx1 := Int.floor_le x
    have hx2 := Int.lt_floor_add_one x
    rw [hind k] at hf1 hf2
    rw [abs_le]
    constructor <;> nlinarith
  linarith

/-- The row polynomial `q k = d·C(k,2) + a k + c`. -/
def q (d : ℕ) (a c : ℤ) (k : ℕ) : ℤ := d * (k.choose 2 : ℤ) + a * k + c

lemma q_real (d : ℕ) (a c : ℤ) (k : ℕ) :
    (q d a c k : ℝ) = d * ((k : ℝ) * (k - 1) / 2) + a * k + c := by
  unfold q
  push_cast
  rw [Nat.cast_choose_two]

lemma q_diff (d : ℕ) (a c : ℤ) (k g : ℕ) :
    ((q d a c (k + g) - q d a c k : ℤ) : ℝ)
      = d * ((g : ℝ) * k + (g : ℝ) * (g - 1) / 2) + a * g := by
  push_cast
  rw [q_real, q_real]
  push_cast
  ring

/-- The bound behind Proposition 6.2: one instance of the successor identity with gap `g`
gives `|(b(θ₂-θ₁) - d g) k| ≤ κ₀` with `κ₀` independent of `k`. -/
theorem slope_bound (θ₁ θ₂ : ℝ) (d b : ℕ) (a c : ℤ) (k g : ℕ) (hg1 : 1 ≤ g) (hg2 : g ≤ 2 * b)
    (hid : ((q d a c (k + g) - q d a c k : ℤ) : ℝ) + b * ⌈θ₁ * ((k + g : ℕ) : ℝ)⌉
      = b * (⌊θ₂ * k⌋ + 1)) :
    |(b * (θ₂ - θ₁) - d * g) * k|
      ≤ d * (2 * b) ^ 2 + |(a : ℝ)| * (2 * b) + b * |θ₁| * (2 * b) + 2 * b := by
  rw [q_diff] at hid
  have hc1 := Int.le_ceil (θ₁ * ((k + g : ℕ) : ℝ))
  have hc2 := Int.ceil_lt_add_one (θ₁ * ((k + g : ℕ) : ℝ))
  have hf1 := Int.floor_le (θ₂ * k)
  have hf2 := Int.lt_floor_add_one (θ₂ * k)
  have hgR1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hgR2 : (g : ℝ) ≤ 2 * b := by exact_mod_cast hg2
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  push_cast at hc1 hc2 hid
  set A : ℝ := (⌈θ₁ * (k + g)⌉ : ℝ) - θ₁ * (k + g) with hA
  set B : ℝ := 1 + (⌊θ₂ * k⌋ : ℝ) - θ₂ * k with hB
  have expr : (b * (θ₂ - θ₁) - d * g) * k
      = (d * ((g : ℝ) * (g - 1) / 2) + a * g + b * θ₁ * g) + (b * A - b * B) := by
    rw [hA, hB]; linear_combination (-1 : ℝ) * hid
  rw [expr]
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hA1 : A ≤ 1 := by rw [hA]; linarith
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hB1 : B ≤ 1 := by rw [hB]; linarith
  have bA0 : 0 ≤ b * A := mul_nonneg hb0 hA0
  have bA1 : b * A ≤ b := mul_le_of_le_one_right hb0 hA1
  have bB0 : 0 ≤ b * B := mul_nonneg hb0 hB0
  have bB1 : b * B ≤ b := mul_le_of_le_one_right hb0 hB1
  have e1 : |(d : ℝ) * ((g : ℝ) * (g - 1) / 2)| ≤ d * (2 * b) ^ 2 := by
    have h0 : 0 ≤ (g : ℝ) * (g - 1) / 2 := by
      have : 0 ≤ (g : ℝ) * (g - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) h0)]
    have : (g : ℝ) * (g - 1) / 2 ≤ (2 * b) ^ 2 := by
      have : (g : ℝ) * (g - 1) ≤ (2 * b) * (2 * b) :=
        mul_le_mul hgR2 (by linarith) (by linarith) (by linarith)
      nlinarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)
  have e2 : |(a : ℝ) * g| ≤ |(a : ℝ)| * (2 * b) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hgR2 (abs_nonneg _)
  have e3 : |(b : ℝ) * θ₁ * g| ≤ b * |θ₁| * (2 * b) := by
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hgR2 (mul_nonneg hb0 (abs_nonneg _))
  have e4 : |(b : ℝ) * A - b * B| ≤ 2 * b := by
    rw [abs_le]; constructor <;> linarith
  have t1 := abs_add_le ((d : ℝ) * ((g : ℝ) * (g - 1) / 2) + a * g + b * θ₁ * g) (b * A - b * B)
  have t2 := abs_add_le ((d : ℝ) * ((g : ℝ) * (g - 1) / 2) + a * g) (b * θ₁ * g)
  have t3 := abs_add_le ((d : ℝ) * ((g : ℝ) * (g - 1) / 2)) (a * g)
  linarith

lemma ceil_eq_floor_add_one_of_irrational {x : ℝ} (hx : Irrational x) :
    ⌈x⌉ = ⌊x⌋ + 1 := by
  rw [Int.ceil_eq_iff]
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 : x ≠ ⌊x⌋ := hx.ne_int _
  push_cast
  constructor
  · rcases lt_or_eq_of_le h1 with h | h
    · linarith
    · exact absurd h.symm h3
  · linarith

set_option maxHeartbeats 800000 in
/-- **Proposition 6.2 and Theorem A in the row model.**

Rows `k` carry the values `q k + b t`, `θ₁ k ≤ t ≤ θ₂ k`.  The hypotheses are what the
tiling of Section 6 provides for large `k`: the next row `succ k` of the same class modulo `b`
lies within `2b`, no row in between has the same class, every class occurs, and the
successor identity (multiplied by `b`) holds.  Then `θ₂ - θ₁ = d` and `θ₁` is rational. -/
theorem tiling_forces_rational (θ₁ θ₂ : ℝ) (d b : ℕ) (hd : 0 < d) (hb : 0 < b) (a c : ℤ)
    (N : ℕ) (succ : ℕ → ℕ)
    (hsucc : ∀ k, N ≤ k → k < succ k ∧ succ k ≤ k + 2 * b)
    (hcls : ∀ k, N ≤ k → q d a c (succ k) % b = q d a c k % b)
    (hgap : ∀ k, N ≤ k → ∀ j, k < j → j < succ k → q d a c j % b ≠ q d a c k % b)
    (hocc : ∀ r : ℤ, 0 ≤ r → r < b → ∀ M : ℕ, ∃ k, M ≤ k ∧ q d a c k % b = r)
    (hid : ∀ k, N ≤ k →
      ((q d a c (succ k) - q d a c k : ℤ) : ℝ) + b * ⌈θ₁ * succ k⌉ = b * (⌊θ₂ * k⌋ + 1)) :
    θ₂ - θ₁ = d ∧ ¬ Irrational θ₁ := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the gap `g k = succ k - k`
  set g : ℕ → ℕ := fun k => succ k - k with hg_def
  have hsg : ∀ k, N ≤ k → succ k = k + g k := fun k hk => by
    have := (hsucc k hk).1; simp only [hg_def]; omega
  have hg1 : ∀ k, N ≤ k → 1 ≤ g k ∧ g k ≤ 2 * b := fun k hk => by
    have := hsucc k hk; simp only [hg_def]; omega
  set κ₀ : ℝ := d * (2 * b) ^ 2 + |(a : ℝ)| * (2 * b) + b * |θ₁| * (2 * b) + 2 * b with hκ₀
  have hslope : ∀ k, N ≤ k → |(b * (θ₂ - θ₁) - d * g k) * k| ≤ κ₀ := by
    intro k hk
    have hid' := hid k hk
    rw [hsg k hk] at hid'
    exact slope_bound θ₁ θ₂ d b a c k (g k) (hg1 k hk).1 (hg1 k hk).2 hid'
  -- all large gaps are equal
  have hκ0 : 0 ≤ κ₀ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * κ₀ + N)
  have hKN : N ≤ K := by
    have : (N : ℝ) < K := by linarith
    exact_mod_cast this.le
  have hKpos : (0 : ℝ) < K := by linarith
  have hconst : ∀ k, K ≤ k → g k = g K := by
    intro k hk
    have hkN : N ≤ k := le_trans hKN hk
    have hkR : (K : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := hslope k hkN
    have h2 := hslope K hKN
    have hkpos : (0 : ℝ) < k := by linarith
    have a1 : |b * (θ₂ - θ₁) - d * g k| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hkpos] at h1
      by_contra hcon; push_neg at hcon
      have : (1 / 2 : ℝ) * k ≤ |b * (θ₂ - θ₁) - d * g k| * k :=
        mul_le_mul_of_nonneg_right hcon hkpos.le
      linarith
    have a2 : |b * (θ₂ - θ₁) - d * g K| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hKpos] at h2
      by_contra hcon; push_neg at hcon
      have : (1 / 2 : ℝ) * K ≤ |b * (θ₂ - θ₁) - d * g K| * K :=
        mul_le_mul_of_nonneg_right hcon hKpos.le
      linarith
    have a3 : |(d : ℝ) * g k - d * g K| < 1 := by
      have h3 := abs_sub_lt_iff.mp a1; have h4 := abs_sub_lt_iff.mp a2
      rw [abs_sub_lt_iff]; constructor <;> linarith
    by_contra hne
    have h5 : (1 : ℝ) ≤ |(g k : ℝ) - g K| := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (g k : ℝ) + 1 ≤ g K := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (g K : ℝ) + 1 ≤ g k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have h6 : (1 : ℝ) ≤ |(d : ℝ) * g k - d * g K| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0:ℝ) < d)]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (d : ℝ) * |(g k : ℝ) - g K| := mul_le_mul hdR h5 zero_le_one (by linarith)
    linarith
  set g₀ := g K with hg₀
  -- `b (θ₂ - θ₁) = d g₀`
  have hδ : (b : ℝ) * (θ₂ - θ₁) = d * g₀ := by
    have := slope_zero (b * (θ₂ - θ₁) - d * g₀) κ₀ K (fun k hk => by
      have := hslope k (le_trans hKN hk); rwa [hconst k hk] at this)
    linarith
  -- the window lemma gives `g₀ = b`
  set cls : ℕ → ℕ := fun k => (q d a c k % b).toNat with hcls_def
  have hclsZ : ∀ k, ((cls k : ℕ) : ℤ) = q d a c k % b := fun k => by
    simp only [hcls_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hb.ne'))
  have hcls_eq : ∀ i j, cls i = cls j ↔ q d a c i % b = q d a c j % b := fun i j => by
    rw [← hclsZ, ← hclsZ, Nat.cast_inj]
  have hgb : g₀ = b := by
    apply window cls b g₀ K (by have := (hg1 K hKN).1; omega)
    · intro k
      have h := hclsZ k
      have : q d a c k % b < b := Int.emod_lt_of_pos _ (by exact_mod_cast hb)
      omega
    · intro k hk
      rw [hcls_eq]
      have := hcls k (le_trans hKN hk)
      rwa [hsg k (le_trans hKN hk), hconst k hk] at this
    · intro k hk j hj0 hjg
      rw [Ne, hcls_eq]
      apply hgap k (le_trans hKN hk) (k + j) (by omega)
      rw [hsg k (le_trans hKN hk), hconst k hk]; omega
    · intro r hr
      obtain ⟨k, hk, hkr⟩ := hocc r (by omega) (by exact_mod_cast hr) K
      refine ⟨k, hk, ?_⟩
      have := hclsZ k
      omega
  have hwidth : θ₂ - θ₁ = d := by
    rw [hgb] at hδ
    have : (b : ℝ) * (θ₂ - θ₁) = b * d := by rw [hδ]; ring
    exact mul_left_cancel₀ hbR.ne' this
  refine ⟨hwidth, ?_⟩
  -- Theorem A: telescoping along `K + b n`
  intro hirr
  have hθ₂ : θ₂ = θ₁ + d := by linarith
  have hstep : ∀ k, K ≤ k →
      (⌊θ₁ * ((k + b : ℕ) : ℝ)⌋ : ℝ) = ⌊θ₁ * k⌋ + (-(d * ((b : ℝ) - 1) / 2) - a) := by
    intro k hk
    have hid' := hid k (le_trans hKN hk)
    rw [hsg k (le_trans hKN hk), hconst k hk, hgb, q_diff] at hid'
    have hirr' : Irrational (θ₁ * ((k + b : ℕ) : ℝ)) :=
      hirr.mul_natCast (by omega)
    rw [ceil_eq_floor_add_one_of_irrational hirr', hθ₂] at hid'
    have hfl : ⌊(θ₁ + d) * k⌋ = ⌊θ₁ * k⌋ + (d * k : ℕ) := by
      rw [← Int.floor_add_natCast]; congr 1; push_cast; ring
    rw [hfl] at hid'
    push_cast at hid' ⊢
    have : (b : ℝ) * (⌊θ₁ * (k + b)⌋ - (⌊θ₁ * k⌋ + (-(d * ((b : ℝ) - 1) / 2) - a))) = 0 := by
      linear_combination hid'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hbR.ne'
    · linarith
  have htel := telescope (θ₁ * K) (θ₁ * b) (-(d * ((b : ℝ) - 1) / 2) - a) (fun n => by
    have := hstep (K + b * n) (by omega)
    push_cast at this
    rw [show θ₁ * K + (n + 1) * (θ₁ * b) = θ₁ * (K + b * n + b) by ring,
        show θ₁ * K + n * (θ₁ * b) = θ₁ * (K + b * n) by ring]
    exact this)
  -- `θ₁ b` would be rational
  have hirrb : Irrational (θ₁ * b) := hirr.mul_natCast (by omega)
  apply hirrb
  refine ⟨(-(d * ((b : ℚ) - 1) / 2) - a), ?_⟩
  rw [htel]; push_cast; ring

end SectorPacking
