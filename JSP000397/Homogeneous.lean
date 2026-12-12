import JSP000397.Powers

open Filter Topology

namespace JSP000397

/-- Agreement on powers and coprime products suffices for arbitrary products. -/
private lemma all_products {g : ℕ → ℝ} (hg : IsAdditive g)
    (hp : ∀ x > 0, ∀ r : ℕ, g (x ^ r) = r * g x) :
    ∀ a > 0, ∀ b > 0, g (a * b) = g a + g b := by
  intro a
  induction a using Nat.recOnMul with
  | zero => simp
  | one => simp [hg.map_one]
  | prime p h =>
    intro _ b hb
    obtain ⟨e, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p h.ne_one
    have hy' : 0 < y := Nat.pos_of_ne_zero (by intro he; simp [he] at hb)
    have hc := h.coprime_iff_not_dvd.mpr hy
    rw [← mul_assoc, ← pow_succ', hg _ (pow_pos h.pos _) y hy' (hc.pow_left _),
      hg _ (pow_pos h.pos _) y hy' (hc.pow_left _), hp p h.pos, hp p h.pos]
    push_cast
    ring
  | mul x y ihx ihy =>
    intro h b hb
    have hx := Nat.pos_of_mul_pos_right h
    have hy := Nat.pos_of_mul_pos_left h
    rw [mul_assoc, ihx hx _ (Nat.mul_pos hy hb), ihy hy _ hb, ihx hx _ hy, add_assoc]

/-- Passing to the power limits preserves coprime additivity. Changing the
index from k to r*k gives homogeneity, hence complete additivity. -/
lemma homogeneous_approximation {f : ℕ → ℝ} {C : ℝ} (hf : IsAdditive f)
    (hC : HasBoundedDiff f C) :
    ∃ g : ℕ → ℝ, (∀ a > 0, ∀ b > 0, g (a * b) = g a + g b) ∧
      HasBoundedDiff g (5 * C) ∧ ∀ x > 0, |g x - f x| ≤ 2 * C := by
  have hex : ∀ x : ℕ, ∃ a : ℝ, |a - f x| ≤ 2 * C ∧
      (0 < x → Tendsto (fun r : ℕ => f (x ^ r) / r) atTop (𝓝 a)) := by
    intro x
    by_cases h : 0 < x
    · obtain ⟨a, ha, he⟩ := power_limit hf hC x h
      exact ⟨a, he, fun _ => ha⟩
    · exact ⟨f x, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC.nonneg,
        fun h' => (h h').elim⟩
  choose g he hlim using hex
  have hg : IsAdditive g := by
    intro x hx y hy hc
    apply tendsto_nhds_unique (hlim _ (Nat.mul_pos hx hy))
    apply ((hlim x hx).add (hlim y hy)).congr'
    filter_upwards with k
    simp only [mul_pow, hf _ (pow_pos hx _) _ (pow_pos hy _) (hc.pow k k), add_div]
  refine ⟨g, all_products hg ?_, ?_, fun x _ => he x⟩
  · intro x hx r
    by_cases hr : r = 0
    · simp [hr, hg.map_one]
    have ht : Tendsto (fun k : ℕ => r * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hr)) tendsto_id
    apply tendsto_nhds_unique (hlim _ (pow_pos hx r))
    apply (((hlim x hx).comp ht).const_mul (r : ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply, Nat.cast_mul, pow_mul]
    field_simp
  · intro n
    have h₁ := he (n + 1)
    have h₂ := he n
    have h₃ := hC n
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith

end JSP000397
