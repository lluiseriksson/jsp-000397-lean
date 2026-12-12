import JSP000397.Defs

open Filter

namespace JSP000397

/-- The coprime squaring iteration `a₀ = a`, `a_{k+1} = a_k (a_k + 1)`. -/
def iterSeq (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => iterSeq a k * (iterSeq a k + 1)

lemma iterSeq_pos {a : ℕ} (ha : 1 ≤ a) : ∀ k : ℕ, 1 ≤ iterSeq a k
  | 0 => ha
  | k + 1 => by
    have hk := iterSeq_pos ha k
    dsimp [iterSeq]
    nlinarith

lemma iterSeq_ge_two_pow {a : ℕ} (ha : 1 ≤ a) : ∀ k : ℕ, 2 ^ (k + 1) ≤ iterSeq a (k + 1)
  | 0 => by
    dsimp [iterSeq]
    nlinarith
  | k + 1 => by
    have ih := iterSeq_ge_two_pow ha k
    dsimp [iterSeq]
    have h1 : 2 ≤ iterSeq a (k + 1) + 1 := by
      have := iterSeq_pos ha (k + 1)
      omega
    calc 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by ring
      _ ≤ iterSeq a (k + 1) * (iterSeq a (k + 1) + 1) := Nat.mul_le_mul ih h1

lemma iterSeq_tendsto_atTop {a : ℕ} (ha : 1 ≤ a) : Tendsto (iterSeq a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b + 1, fun k hk => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  have h2 := iterSeq_ge_two_pow ha m
  change b ≤ iterSeq a (m + 1)
  omega

lemma iterSeq_add_one_le (a : ℕ) : ∀ k : ℕ, iterSeq a k + 1 ≤ (a + 1) ^ (2 ^ k)
  | 0 => by simp [iterSeq]
  | k + 1 => by
    have ih := iterSeq_add_one_le a k
    dsimp [iterSeq]
    have hsq : iterSeq a k * (iterSeq a k + 1) + 1 ≤ (iterSeq a k + 1) ^ 2 := by nlinarith
    calc iterSeq a k * (iterSeq a k + 1) + 1
        ≤ (iterSeq a k + 1) ^ 2 := hsq
      _ ≤ ((a + 1) ^ (2 ^ k)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (a + 1) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, ← pow_succ]

lemma IsAdditive.neg {g : ℕ → ℝ} (hg : IsAdditive g) : IsAdditive (fun n => -g n) := by
  intro a ha b hb hcop
  dsimp only
  rw [hg a ha b hb hcop]
  ring

lemma HasBoundedDiff.neg {g : ℕ → ℝ} {K : ℝ} (hK : HasBoundedDiff g K) :
    HasBoundedDiff (fun n => -g n) K := by
  intro n
  have hrew : -g (n + 1) - -g n = -(g (n + 1) - g n) := by ring
  rw [hrew, abs_neg]
  exact hK n

lemma iterSeq_lower {g : ℕ → ℝ} {K : ℝ} (hg : IsAdditive g) (hK : HasBoundedDiff g K)
    {a : ℕ} (ha : 1 ≤ a) :
    ∀ k : ℕ, (2 : ℝ) ^ k * (g a - K) ≤ g (iterSeq a k) - K
  | 0 => by simp [iterSeq]
  | k + 1 => by
    have ih := iterSeq_lower hg hK ha k
    set x := iterSeq a k
    have hx : 1 ≤ x := iterSeq_pos ha k
    have hcop : x.Coprime (x + 1) := by simp
    have hadd : g (x * (x + 1)) = g x + g (x + 1) := hg x hx (x + 1) (by omega) hcop
    have hdiff : g x - K ≤ g (x + 1) := by
      have := (abs_le.mp (hK x)).1
      linarith
    have hstep : 2 * (g x - K) ≤ g (x * (x + 1)) - K := by linarith
    dsimp [iterSeq]
    calc (2 : ℝ) ^ (k + 1) * (g a - K)
        = 2 * ((2 : ℝ) ^ k * (g a - K)) := by ring
      _ ≤ 2 * (g x - K) := by linarith
      _ ≤ g (x * (x + 1)) - K := hstep

/-- If `g n ≤ M * log n` eventually (with `M ≥ 0`), then `g a ≤ M * log (a + 1) + K` for all `a ≥ 1`. -/
lemma le_mul_log_add_of_eventually {g : ℕ → ℝ} {K M : ℝ}
    (hg : IsAdditive g) (hK : HasBoundedDiff g K) (hM : 0 ≤ M)
    (hev : ∀ᶠ n : ℕ in atTop, g n ≤ M * Real.log n) :
    ∀ a ≥ 1, g a ≤ M * Real.log (a + 1 : ℕ) + K := by
  intro a ha
  have hK0 : 0 ≤ K := hK.nonneg
  have hpull : ∀ᶠ k : ℕ in atTop, g (iterSeq a k) ≤ M * Real.log (iterSeq a k) :=
    (iterSeq_tendsto_atTop ha).eventually hev
  obtain ⟨k, hk⟩ := hpull.exists
  have hlow := iterSeq_lower hg hK ha k
  have hx_pos : (0 : ℝ) < (iterSeq a k : ℝ) := Nat.cast_pos.mpr (iterSeq_pos ha k)
  have hle_pow : ((iterSeq a k : ℕ) : ℝ) ≤ (((a + 1 : ℕ) : ℝ)) ^ (2 ^ k) := by
    have h1 : iterSeq a k ≤ (a + 1) ^ (2 ^ k) :=
      le_trans (Nat.le_succ _) (iterSeq_add_one_le a k)
    exact_mod_cast h1
  have hlog_le : Real.log (iterSeq a k : ℝ) ≤ (2 : ℝ) ^ k * Real.log ((a + 1 : ℕ) : ℝ) := by
    calc Real.log (iterSeq a k : ℝ)
        ≤ Real.log ((((a + 1 : ℕ) : ℝ)) ^ (2 ^ k)) := Real.log_le_log hx_pos hle_pow
      _ = ((2 ^ k : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := Real.log_pow _ _
      _ = (2 : ℝ) ^ k * Real.log ((a + 1 : ℕ) : ℝ) := by push_cast; rfl
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcomb : (2 : ℝ) ^ k * (g a - K) ≤ (2 : ℝ) ^ k * (M * Real.log ((a + 1 : ℕ) : ℝ)) := by
    calc (2 : ℝ) ^ k * (g a - K)
        ≤ g (iterSeq a k) - K := hlow
      _ ≤ M * Real.log (iterSeq a k : ℝ) - K := by linarith
      _ ≤ M * ((2 : ℝ) ^ k * Real.log ((a + 1 : ℕ) : ℝ)) - K := by nlinarith
      _ ≤ (2 : ℝ) ^ k * (M * Real.log ((a + 1 : ℕ) : ℝ)) := by linarith
  have hdiv : g a - K ≤ M * Real.log ((a + 1 : ℕ) : ℝ) := le_of_mul_le_mul_left hcomb h2pos
  linarith

/-- Global two-sided bound from an asymptotic `|g n| ≤ (λ + ε) * log n` bound. -/
lemma abs_le_lam_log_add {g : ℕ → ℝ} {K lam : ℝ}
    (hg : IsAdditive g) (hK : HasBoundedDiff g K) (hlam : 0 ≤ lam)
    (hev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, |g n| ≤ (lam + ε) * Real.log n) :
    ∀ a ≥ 1, |g a| ≤ lam * Real.log (a + 1 : ℕ) + K := by
  intro a ha
  have hlog_pos : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 1))
  suffices h : ∀ ε > 0, |g a| ≤ (lam + ε) * Real.log ((a + 1 : ℕ) : ℝ) + K by
    by_contra hlt
    push Not at hlt
    set δ := |g a| - (lam * Real.log ((a + 1 : ℕ) : ℝ) + K)
    have hδ : 0 < δ := by linarith
    have hlog_gt : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
    have hspec := h (δ / (2 * Real.log ((a + 1 : ℕ) : ℝ))) (by positivity)
    have hmul : δ / (2 * Real.log ((a + 1 : ℕ) : ℝ)) * Real.log ((a + 1 : ℕ) : ℝ) = δ / 2 := by
      field_simp
    linarith
  intro ε hε
  have hM : 0 ≤ lam + ε := by linarith
  have hpos : ∀ᶠ n : ℕ in atTop, g n ≤ (lam + ε) * Real.log n :=
    (hev ε hε).mono fun n hn => le_trans (le_abs_self _) hn
  have hneg : ∀ᶠ n : ℕ in atTop, -g n ≤ (lam + ε) * Real.log n :=
    (hev ε hε).mono fun n hn => le_trans (neg_le_abs _) hn
  rw [abs_le]
  constructor
  · have := le_mul_log_add_of_eventually hg.neg hK.neg hM hneg a ha
    linarith
  · exact le_mul_log_add_of_eventually hg hK hM hpos a ha

/-- If `f n - c * log n = o(log n)`, then `f n - c * log n = O(1)`. -/
lemma isBigO_one_of_sub_littleO_log {f : ℕ → ℝ} {C c : ℝ}
    (hf : IsAdditive f) (hC : HasBoundedDiff f C)
    (hsmall : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, |f n - c * Real.log n| ≤ ε * Real.log n) :
    (fun n : ℕ => f n - c * Real.log n) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  let g : ℕ → ℝ := fun n => f n - c * Real.log n
  have hg : IsAdditive g := hf.sub_mul_log c
  have hK : HasBoundedDiff g (C + |c|) := hC.sub_mul_log c
  have hbd := abs_le_lam_log_add hg hK le_rfl (by simpa [g] using hsmall)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C + |c|, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := hbd n hn
  simp only [zero_mul, zero_add] at h1
  simpa [Real.norm_eq_abs, g] using h1

end JSP000397
