import Mathlib

namespace JSP000397

/-- An arithmetic function `f : ℕ → ℝ` is additive on positive coprime integers. -/
def IsAdditive (f : ℕ → ℝ) : Prop :=
  ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b

/-- An arithmetic function has bounded first differences `|f (n + 1) - f n| ≤ C`. -/
def HasBoundedDiff (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, |f (n + 1) - f n| ≤ C

lemma IsAdditive.map_one {f : ℕ → ℝ} (hf : IsAdditive f) : f 1 = 0 := by
  have h := hf 1 Nat.one_pos 1 Nat.one_pos (Nat.coprime_one_left 1)
  simp only [mul_one] at h
  linarith

lemma IsAdditive.sub_mul_log {f : ℕ → ℝ} (hf : IsAdditive f) (c : ℝ) :
    IsAdditive (fun n => f n - c * Real.log n) := by
  intro a ha b hb hcop
  dsimp only
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [hf a ha b hb hcop, Nat.cast_mul, Real.log_mul ha' hb']
  ring

lemma IsAdditive.smul {f : ℕ → ℝ} (hf : IsAdditive f) (α : ℝ) :
    IsAdditive (fun n => α * f n) := by
  intro a ha b hb hcop
  dsimp only
  rw [hf a ha b hb hcop]
  ring

lemma HasBoundedDiff.nonneg {f : ℕ → ℝ} {C : ℝ} (hC : HasBoundedDiff f C) : 0 ≤ C :=
  le_trans (abs_nonneg _) (hC 0)

lemma HasBoundedDiff.abs_sub_le_of_le {f : ℕ → ℝ} {C : ℝ} (hC : HasBoundedDiff f C)
    {m n : ℕ} (hmn : m ≤ n) : |f n - f m| ≤ C * (n - m : ℕ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep : f (k + 1) - f m = (f (k + 1) - f k) + (f k - f m) := by ring
    rw [hstep]
    calc |f (k + 1) - f k + (f k - f m)|
        ≤ |f (k + 1) - f k| + |f k - f m| := abs_add_le _ _
      _ ≤ C + C * (k - m : ℕ) := add_le_add (hC k) ih
      _ = C * (k + 1 - m : ℕ) := by
          rw [Nat.succ_sub hmk]
          push_cast
          ring

lemma HasBoundedDiff.abs_sub_le {f : ℕ → ℝ} {C : ℝ} (hC : HasBoundedDiff f C) (m n : ℕ) :
    |f m - f n| ≤ C * |(m : ℝ) - n| := by
  rcases le_total m n with h | h
  · rw [abs_sub_comm, abs_sub_comm (m : ℝ) n]
    have h1 := hC.abs_sub_le_of_le h
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← Nat.cast_sub h]
  · have h1 := hC.abs_sub_le_of_le h
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← Nat.cast_sub h]

lemma abs_log_succ_sub_log_le (n : ℕ) :
    |Real.log (n + 1 : ℕ) - Real.log (n : ℕ)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hn_pos)]
      congr 1
      push_cast
      field_simp
    rw [h1]
    have hnonneg : 0 ≤ Real.log (1 + 1 / (n : ℝ)) :=
      Real.log_nonneg (by linarith [div_pos one_pos hn_pos])
    rw [abs_of_nonneg hnonneg]
    have hle : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))
      linarith
    have hinv : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith

lemma HasBoundedDiff.sub_mul_log {f : ℕ → ℝ} {C : ℝ} (hC : HasBoundedDiff f C) (c : ℝ) :
    HasBoundedDiff (fun n => f n - c * Real.log n) (C + |c|) := by
  intro n
  have hrew : (f (n + 1) - c * Real.log (n + 1 : ℕ)) - (f n - c * Real.log (n : ℕ)) =
      (f (n + 1) - f n) - c * (Real.log (n + 1 : ℕ) - Real.log (n : ℕ)) := by ring
  rw [hrew]
  calc |(f (n + 1) - f n) - c * (Real.log (n + 1 : ℕ) - Real.log (n : ℕ))|
      ≤ |f (n + 1) - f n| + |c * (Real.log (n + 1 : ℕ) - Real.log (n : ℕ))| := abs_sub _ _
    _ = |f (n + 1) - f n| + |c| * |Real.log (n + 1 : ℕ) - Real.log (n : ℕ)| := by rw [abs_mul]
    _ ≤ C + |c| * 1 := add_le_add (hC n) (mul_le_mul_of_nonneg_left (abs_log_succ_sub_log_le n) (abs_nonneg c))
    _ = C + |c| := by ring

lemma HasBoundedDiff.smul {f : ℕ → ℝ} {C : ℝ} (hC : HasBoundedDiff f C) {α : ℝ} (hα : 0 ≤ α) :
    HasBoundedDiff (fun n => α * f n) (α * C) := by
  intro n
  rw [← mul_sub, abs_mul, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (hC n) hα

/-- Elementary `O(log n)` upper bound on any additive function with bounded first differences. -/
lemma abs_le_mul_log_add {f : ℕ → ℝ} {C : ℝ} (hf : IsAdditive f) (hC : HasBoundedDiff f C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n ≥ 1, |f n| ≤ A * Real.log n + B := by
  have hC0 : 0 ≤ C := hC.nonneg
  let K : ℝ := |f 2| + 2 * C
  have hK0 : 0 ≤ K := by positivity
  let A : ℝ := K / Real.log (4 / 3 : ℝ)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := div_nonneg hK0 hlog43.le
  let B : ℝ := max (|f 2|) (|f 3|)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨A, B, hA0, hB0, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h4 : n < 4
    · interval_cases n
      · rw [hf.map_one, abs_zero, Nat.cast_one, Real.log_one, mul_zero, zero_add]
        exact hB0
      · have hlog2 : 0 ≤ Real.log (2 : ℕ) := Real.log_nonneg (by norm_num)
        calc |f 2| ≤ B := le_max_left _ _
          _ ≤ A * Real.log (2 : ℕ) + B := by nlinarith
      · have hlog3 : 0 ≤ Real.log (3 : ℕ) := Real.log_nonneg (by norm_num)
        calc |f 3| ≤ B := le_max_right _ _
          _ ≤ A * Real.log (3 : ℕ) + B := by nlinarith
    · have h4 : 4 ≤ n := Nat.le_of_not_lt h4
      set m := n / 4 with hm_def
      have hm1 : 1 ≤ m := Nat.div_pos h4 (by norm_num)
      have hrem : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      have hn_eq : n = 4 * m + n % 4 := (Nat.div_add_mod n 4).symm
      have hcop : (2 : ℕ).Coprime (2 * m + 1) := by
        rw [Nat.coprime_two_left]
        exact ⟨m, by omega⟩
      have h4m2 : f (4 * m + 2) = f 2 + f (2 * m + 1) := by
        have hmul : 4 * m + 2 = 2 * (2 * m + 1) := by ring
        rw [hmul]
        exact hf 2 (by norm_num) (2 * m + 1) (by omega) hcop
      have hdiff : |f n - f (4 * m + 2)| ≤ 2 * C := by
        have h1 := hC.abs_sub_le n (4 * m + 2)
        have hdist : |(n : ℝ) - ((4 * m + 2 : ℕ) : ℝ)| ≤ 2 := by
          have hn_real : (n : ℝ) = 4 * (m : ℝ) + ((n % 4 : ℕ) : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hn_eq
            simpa [Nat.cast_add, Nat.cast_mul] using this
          have hsub : (n : ℝ) - ((4 * m + 2 : ℕ) : ℝ) = ((n % 4 : ℕ) : ℝ) - 2 := by
            rw [hn_real]
            push_cast
            ring
          rw [hsub]
          have h0 : (0 : ℝ) ≤ (n % 4 : ℕ) := Nat.cast_nonneg _
          have h3 : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hrem
          rw [abs_le]
          constructor <;> linarith
        calc |f n - f (4 * m + 2)| ≤ C * |(n : ℝ) - ((4 * m + 2 : ℕ) : ℝ)| := h1
          _ ≤ C * 2 := mul_le_mul_of_nonneg_left hdist hC0
          _ = 2 * C := by ring
      have hlt : 2 * m + 1 < n := by omega
      have hih := ih (2 * m + 1) hlt (by omega)
      have hratio : (4 / 3 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h4m_le : (4 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * m ≤ n)
        have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        push_cast
        linarith
      have hlog_step : Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.log (4 / 3 : ℝ) ≤ Real.log (n : ℝ) := by
        have hpos1 : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
        rw [← Real.log_mul (ne_of_gt hpos1) (by norm_num)]
        exact Real.log_le_log (by positivity) (by linarith)
      have hfn : |f n| ≤ |f (2 * m + 1)| + K := by
        have htri : |f n| ≤ |f n - f (4 * m + 2)| + |f (4 * m + 2)| := by
          calc |f n| = |(f n - f (4 * m + 2)) + f (4 * m + 2)| := by ring_nf
            _ ≤ |f n - f (4 * m + 2)| + |f (4 * m + 2)| := abs_add_le _ _
        have htri2 : |f (4 * m + 2)| ≤ |f 2| + |f (2 * m + 1)| := by
          rw [h4m2]
          exact abs_add_le _ _
        linarith
      have hAK : A * Real.log (4 / 3 : ℝ) = K := div_mul_cancel₀ K (ne_of_gt hlog43)
      calc |f n| ≤ |f (2 * m + 1)| + K := hfn
        _ ≤ (A * Real.log ((2 * m + 1 : ℕ) : ℝ) + B) + A * Real.log (4 / 3 : ℝ) := by linarith
        _ = A * (Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.log (4 / 3 : ℝ)) + B := by ring
        _ ≤ A * Real.log (n : ℝ) + B := by nlinarith

end JSP000397
