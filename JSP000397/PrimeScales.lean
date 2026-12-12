import JSP000397.WirsingStep1
import ErdosProblems.Erdos491.PrimeDensity
import ErdosProblems.Erdos491.DensityContradiction

/-!
We use the prime density and finite sieve estimates from plby/lean-proofs.
Write the two densities with a common logarithmic factor, at scales X^k
and X^(4k). The sieve then supplies q ∣ n*u + 1 with a small u.
-/

open Filter Erdos491

namespace JSP000397

variable {g : ℕ → ℝ} {K : ℝ}

private lemma dense_at_power (hg : PosCompletelyAdditive g) (hK : HasBoundedDiff g K)
    {p : ℕ} (hp : p.Prime) (hpg : 0 < g p) {m : ℕ} (hm : 0 < m) :
    ∃ L : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ n ∈ S, n.Prime ∧ X ^ m < n ∧ n ≤ L * X ^ m ∧ 0 < g n) ∧
      d * ((X ^ m : ℕ) : ℝ) ≤ S.card * Real.log X := by
  obtain ⟨L, _, d, hd, h⟩ :=
    positive_prime_density hg hK.nonneg (fun n _ => hK n) hp hpg
  refine ⟨L, d / m, by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop hm.ne').eventually h] with X hX
  refine ⟨positivePrimesBetween g (X ^ m) (L * X ^ m),
    fun n hn => (mem_positivePrimesBetween ..).mp hn, ?_⟩
  rw [Nat.cast_pow, Real.log_pow] at hX
  rw [Nat.cast_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (m : ℝ))]
  linarith

/-- Two sets detected by positive values must meet through a short affine relation. -/
private lemma affine_meeting {h : ℕ → ℝ} {D : ℝ}
    (hg : PosCompletelyAdditive g) (hK : HasBoundedDiff g K)
    (hh : PosCompletelyAdditive h) (hD : HasBoundedDiff h D)
    {p r : ℕ} (hp : p.Prime) (hpg : 0 < g p) (hr : r.Prime) (hrh : 0 < h r)
    {k : ℕ} (hk : 0 < k) :
    ∃ X n q u : ℕ, 1 ≤ Real.log X ∧ 0 < n ∧ n ≤ X ^ (5 * k) ∧ X ^ k < q ∧
      0 < u ∧ u ≤ X ∧ 0 < g q ∧ 0 < h n ∧ q ∣ n * u + 1 := by
  obtain ⟨L, d, hd, hQ⟩ := dense_at_power hg hK hp hpg hk
  obtain ⟨M, e, he, hP⟩ := dense_at_power hh hD hr hrh (Nat.mul_pos hk (by decide : 0 < 4))
  by_contra hn
  apply not_dense_affine_avoidance k M L he hd
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hQ, hP, eventually_ge_atTop M, ht.eventually (eventually_ge_atTop 1)]
    with X hq hp' hM hX
  obtain ⟨Q, hq, dq⟩ := hq
  obtain ⟨P, hp', dp⟩ := hp'
  rw [pow_mul, Nat.cast_pow (X ^ k)] at dp
  refine ⟨P, Q, ?_, ?_, dp, dq, ?_⟩
  · intro q hq'
    obtain ⟨ha, hb, hc, _⟩ := hq q hq'
    exact ⟨ha, (Nat.le_self_pow hk.ne' X).trans_lt hb, hc⟩
  · intro n hn'
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa only [pow_mul] using (hp' n hn').2.2.1
  · intro n hn' q hq' u hu hu' hdiv
    obtain ⟨ha, _, hb, hc⟩ := hp' n hn'
    obtain ⟨_, hl, _, hgq⟩ := hq q hq'
    apply hn
    refine ⟨X, n, q, u, hX, ha.pos, hb.trans ?_, hl, hu, hu', hgq, hc, hdiv⟩
    rw [show 5 * k = k + k * 4 by omega, pow_add]
    exact Nat.mul_le_mul_right _ (hM.trans (Nat.le_self_pow hk.ne' X))

/-- For a nonnegative function, one positive prime slope forces a uniform
positive lower bound on all prime slopes. -/
lemma slope_floor (hg : PosCompletelyAdditive g) (hK : HasBoundedDiff g K)
    (h₀ : ∀ n > 0, 0 ≤ g n) {p : ℕ} (hp : p.Prime) {b : ℝ} (hb : 0 < b)
    (hp' : 8 * b * Real.log p < g p) :
    ∀ r : ℕ, r.Prime → b * Real.log r ≤ g r := by
  intro r hr
  by_contra! hr'
  have ha : IsAdditive g := fun _ hx _ hy _ => hg hx hy
  obtain ⟨A, B, hA, hB, hbound⟩ := abs_le_mul_log_add ha hK
  have hK₀ := hK.nonneg
  obtain ⟨k, hk⟩ := exists_nat_gt ((A + B + K) / b)
  have hk' := (div_lt_iff₀ hb).mp hk
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    rw [he, Nat.cast_zero, zero_mul] at hk'
    linarith)
  have hneg : PosCompletelyAdditive (fun n => -(g n - b * Real.log n)) := by
    intro x y hx hy
    simpa only [neg_add] using congrArg Neg.neg (hg.sub_const_mul_log b hx hy)
  obtain ⟨X, n, q, u, hX, hn, hnX, hq, hu, huX, hhigh, hlow, hdiv⟩ :=
    affine_meeting (hg.sub_const_mul_log (8 * b)) (hK.sub_mul_log (8 * b))
      hneg (hK.sub_mul_log b).neg hp (sub_pos.mpr hp') hr (neg_pos.mpr (sub_neg.mpr hr')) hk₀
  have hx : 0 < X := hu.trans_le huX
  have hql : 0 < q := (pow_pos hx k).trans hq
  have hqn : g q ≤ g (n * u + 1) := by
    obtain ⟨v, hv⟩ := hdiv
    have hv' : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ Nat.succ_pos (n * u) : 0 < q * v)
    rw [hv, hg hql hv']
    exact le_add_of_nonneg_right (h₀ _ hv')
  have hqlog := Real.log_le_log (by positivity : 0 < ((X ^ k : ℕ) : ℝ))
    (Nat.cast_le.mpr hq.le)
  have hnlog := Real.log_le_log (by positivity : 0 < (n : ℝ)) (Nat.cast_le.mpr hnX)
  have hulog := Real.log_le_log (by positivity : 0 < (u : ℝ)) (Nat.cast_le.mpr huX)
  rw [Nat.cast_pow, Real.log_pow] at hqlog hnlog
  push_cast at hnlog
  have hupper := (abs_le.mp (hK (n * u))).2
  rw [hg hn hu] at hupper
  have hu' := (le_abs_self _).trans (hbound u hu)
  have hmargin := mul_lt_mul_of_pos_right hk' (show 0 < Real.log X by linarith)
  have hcost := mul_le_mul_of_nonneg_left hX (add_nonneg hB hK₀)
  have hlarge := mul_le_mul_of_nonneg_left hqlog (show 0 ≤ 8 * b by positivity)
  have hsmall := mul_le_mul_of_nonneg_left hnlog hb.le
  have hrest := mul_le_mul_of_nonneg_left hulog hA
  have hpos : 0 < b * k * Real.log X := mul_pos (by positivity) (by linarith)
  linarith only [hpos, hlarge, hsmall, hmargin, hcost, hrest, hu', hupper, hqn, hhigh, hlow]

end JSP000397
