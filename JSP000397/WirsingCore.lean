import JSP000397.Homogeneous
import JSP000397.PrimeScales

open Filter Erdos491

namespace JSP000397

private lemma extend_lower {g : ℕ → ℝ} (hg : PosCompletelyAdditive g)
    {c : ℝ} (h : ∀ p : ℕ, p.Prime → c * Real.log p ≤ g p) :
    ∀ x : ℕ, 0 < x → c * Real.log x ≤ g x := by
  intro x
  induction x using Nat.recOnMul with
  | zero => simp
  | one => simp [hg.one_eq_zero]
  | prime p hp => exact fun _ => h p hp
  | mul x y ihx ihy =>
    intro hxy
    have hx := Nat.pos_of_mul_pos_right hxy
    have hy := Nat.pos_of_mul_pos_left hxy
    rw [hg hx hy, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
    exact add_le_add (ihx hx) (ihy hy)

/-- Subtract the greatest common lower slope. A strictly positive residual
on any prime would improve that lower slope by a fixed positive amount. -/
lemma exact_log {g : ℕ → ℝ} {K : ℝ} (hg : PosCompletelyAdditive g)
    (hK : HasBoundedDiff g K) : ∃ c : ℝ, ∀ n > 0, g n = c * Real.log n := by
  let S := {s : ℝ | ∀ p : ℕ, p.Prime → s * Real.log p ≤ g p}
  have hlog (p : ℕ) (hp : p.Prime) : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hne : S.Nonempty := by
    obtain ⟨A, B, _, hB, h⟩ :=
      abs_le_mul_log_add (show IsAdditive g from fun _ hx _ hy _ => hg hx hy) hK
    refine ⟨-(A + B / Real.log 2), ?_⟩
    intro p hp
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle : Real.log 2 ≤ Real.log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
    have ha := mul_le_mul_of_nonneg_left hle (div_nonneg hB ht.le)
    rw [div_mul_cancel₀ _ ht.ne'] at ha
    linarith [(abs_le.mp (h p hp.pos)).1]
  have hb : BddAbove S :=
    ⟨g 2 / Real.log (2 : ℕ), fun _ hs => (le_div_iff₀ (hlog 2 Nat.prime_two)).mpr
      (hs 2 Nat.prime_two)⟩
  let c := sSup S
  have hc : c ∈ S := by
    intro p hp
    apply (le_div_iff₀ (hlog _ hp)).mp
    exact csSup_le hne fun s hs => (le_div_iff₀ (hlog _ hp)).mpr (hs p hp)
  let u := fun n : ℕ => g n - c * Real.log n
  have hu : PosCompletelyAdditive u := hg.sub_const_mul_log c
  have h₀ : ∀ n > 0, 0 ≤ u n := fun n hn => sub_nonneg.mpr (extend_lower hg hc n hn)
  have hu' (p : ℕ) (hp : p.Prime) : u p ≤ 0 := by
    by_contra! h
    let b := u p / (16 * Real.log p)
    have hl := hlog p hp
    have hb' : 0 < b := div_pos h (by positivity)
    have he : 8 * b * Real.log p = u p / 2 := by unfold b; field_simp; ring
    have hfloor := slope_floor hu (hK.sub_mul_log c) h₀ hp hb' (by linarith)
    have hmem : c + b ∈ S := by
      intro r hr
      have hh : b * Real.log r ≤ g r - c * Real.log r := hfloor r hr
      linarith
    have : c + b ≤ c := le_csSup hb hmem
    linarith
  have hneg : PosCompletelyAdditive (fun n => -u n) := by
    intro x y hx hy
    simp [hu hx hy, add_comm]
  refine ⟨c, fun n hn => sub_eq_zero.mp (le_antisymm ?_ (h₀ n hn))⟩
  have hh := extend_lower hneg (c := 0) (fun p hp => by simpa using hu' p hp) n hn
  simpa [u] using hh

lemma wirsing {f : ℕ → ℝ} {C : ℝ} (hf : IsAdditive f) (hC : HasBoundedDiff f C) :
    ∃ c : ℝ, (fun n : ℕ => f n - c * Real.log n) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  obtain ⟨g, hg, hgap, hclose⟩ := homogeneous_approximation hf hC
  obtain ⟨c, hc⟩ := exact_log (g := g) (fun {x y} hx hy => hg x hx y hy) hgap
  refine ⟨c, isBigO_one_of_sub_littleO_log hf hC ?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (2 * C / ε))]
    with n hn h
  rw [← hc n hn, abs_sub_comm, mul_comm ε]
  exact (hclose n hn).trans ((div_le_iff₀ hε).mp h)

end JSP000397
