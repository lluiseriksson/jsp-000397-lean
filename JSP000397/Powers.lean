import JSP000397.Defs

/-!
For fixed x, geometric sums give a good estimate along multiples of x - 1.
Comparing two such progressions at common multiples removes the x-dependent
error. This yields a Cauchy criterion for the full sequence f(x^r)/r.
-/

open Filter Topology Finset

namespace JSP000397

variable {f : ℕ → ℝ} {C : ℝ}

private lemma geometric (hf : IsAdditive f) (hC : HasBoundedDiff f C)
    (x : ℕ) (hx : 1 < x) (t : ℕ) :
    let S := ∑ i ∈ range (t + 1), x ^ i
    0 < S ∧ S ≡ t + 1 [MOD x - 1] ∧ |f S - t * f x| ≤ t * C := by
  induction t with
  | zero => simp [hf.map_one, Nat.ModEq]
  | succ t ih =>
    obtain ⟨hs, hm, he⟩ := ih
    let S := ∑ i ∈ range (t + 1), x ^ i
    have hcop : x.Coprime S := by
      unfold S
      rw [geom_sum_succ, Nat.add_comm]
      simp
    have hx1 : x ≡ 1 [MOD x - 1] := ((Nat.modEq_iff_dvd' hx.le).mpr dvd_rfl).symm
    dsimp only
    rw [geom_sum_succ]
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [one_mul] using (hx1.mul hm).add (Nat.ModEq.refl 1)
    · have h := hC (x * S)
      rw [hf x (by omega) S hs hcop] at h
      change |f (x * S + 1) - ↑(t + 1) * f x| ≤ ↑(t + 1) * C
      push_cast
      change |f S - _| ≤ _ at he
      rw [abs_le] at h he ⊢
      constructor <;> linarith

private lemma progression (hf : IsAdditive f) (hC : HasBoundedDiff f C)
    {x t : ℕ} (hx : 1 < x) (ht : 0 < t) (hd : x - 1 ∣ t) :
    |f (x ^ t) - t * f x| ≤ t * C + (x + 3 : ℝ) * C := by
  obtain ⟨hs, hm, he⟩ := geometric hf hC x hx t
  let S := ∑ i ∈ range (t + 1), x ^ i
  have hc : S.Coprime (x - 1) := by
    have hm' : S ≡ 1 [MOD x - 1] :=
      hm.trans ((Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl 1))
    exact hm'.gcd_eq.trans (Nat.gcd_one_left _)
  have heq : S * (x - 1) + 1 = x ^ (t + 1) := by
    simpa only [Nat.sub_add_cancel hx.le, S] using geom_sum_mul_add (x - 1) (t + 1)
  have h₁ := hC (S * (x - 1))
  rw [heq, hf S hs _ (by omega) hc, pow_succ'] at h₁
  have h₂ := hC (x - 1)
  rw [Nat.sub_add_cancel hx.le] at h₂
  have h₃ := hC (x ^ t)
  have h₄ := hC.abs_sub_le_of_le (Nat.le_add_right (x * x ^ t) x)
  have hc' : x.Coprime (x ^ t + 1) :=
    Nat.Coprime.of_dvd_left (dvd_pow_self _ ht.ne') (by simp)
  rw [← mul_add_one, hf x (by omega) _ (by omega) hc', mul_add_one, Nat.add_sub_cancel_left] at h₄
  change |f S - _| ≤ _ at he
  rw [abs_le] at h₁ h₂ h₃ h₄ he ⊢
  constructor <;> linarith

/-- Synchronize progressions for x and x^r, then let the common multiplier grow. -/
lemma power_error (hf : IsAdditive f) (hC : HasBoundedDiff f C)
    {x : ℕ} (hx : 0 < x) {r : ℕ} (hr : 0 < r) :
    |f (x ^ r) - r * f x| ≤ (r + 1 : ℝ) * C := by
  rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h | hx
  · change 1 = x at h
    subst x
    simp only [one_pow, hf.map_one, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) hC.nonneg
  have hy : 1 < x ^ r := one_lt_pow₀ hx hr.ne'
  by_contra! h
  let δ := |f (x ^ r) - r * f x| - (r + 1 : ℝ) * C
  have hδ : 0 < δ := sub_pos.mpr h
  let B := ((x : ℝ) + 3) * C + ((↑(x ^ r) : ℝ) + 3) * C
  obtain ⟨k, hk⟩ := exists_nat_gt (B / δ)
  let t := (x - 1) * (x ^ r - 1) * (k + 1)
  have ht : k < t := Nat.lt_of_succ_le
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have ht' : 0 < t := by omega
  have hb : B < t * δ := (div_lt_iff₀ hδ).mp (hk.trans (Nat.cast_lt.mpr ht))
  have h₁ := progression hf hC hx (Nat.mul_pos hr ht')
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have h₂ := progression hf hC hy ht' (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [← pow_mul] at h₂
  rw [Nat.cast_mul] at h₁
  dsimp only [B, δ] at hb
  rw [abs_le] at h₁ h₂
  rcases le_total 0 (f (x ^ r) - r * f x) with ha | ha
  · rw [abs_of_nonneg ha] at hb
    linarith
  · rw [abs_of_nonpos ha] at hb
    linarith

private lemma compare_powers (hf : IsAdditive f) (hC : HasBoundedDiff f C)
    {x r s : ℕ} (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) :
    dist (f (x ^ (r * s)) / ↑(r * s)) (f (x ^ r) / r) ≤ 2 * C / r := by
  have hr' : (0 : ℝ) < r := by positivity
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have he := power_error hf hC (pow_pos hx r) hs
  rw [← pow_mul] at he
  rw [Real.dist_eq, Nat.cast_mul, show f (x ^ (r * s)) / ((r : ℝ) * s) - f (x ^ r) / r =
      (f (x ^ (r * s)) - s * f (x ^ r)) / ((r : ℝ) * s) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * s), div_le_div_iff₀ (by positivity) hr']
  have hb : |f (x ^ (r * s)) - s * f (x ^ r)| ≤ 2 * C * s :=
    he.trans (by nlinarith [hC.nonneg])
  nlinarith [mul_le_mul_of_nonneg_right hb hr'.le]

lemma power_limit (hf : IsAdditive f) (hC : HasBoundedDiff f C) (x : ℕ) (hx : 0 < x) :
    ∃ a : ℝ, Tendsto (fun r : ℕ => f (x ^ r) / r) atTop (𝓝 a) ∧ |a - f x| ≤ 2 * C := by
  have hseq : CauchySeq (fun r : ℕ => f (x ^ r) / r) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hz : Tendsto (fun r : ℕ => 2 * C / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hz.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0))
    refine ⟨N, ?_⟩
    intro r hr s hs
    obtain ⟨er, hr'⟩ := hN r hr
    obtain ⟨es, hs'⟩ := hN s hs
    have h₁ := (compare_powers hf hC hx hr' hs').trans_lt er
    have h₂ := (compare_powers hf hC hx hs' hr').trans_lt es
    rw [Nat.mul_comm s r] at h₂
    rw [dist_comm] at h₁
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨a, ha, le_of_tendsto (ha.sub_const (f x)).abs ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr
  simpa [Real.dist_eq] using compare_powers hf hC hx Nat.one_pos hr

end JSP000397
