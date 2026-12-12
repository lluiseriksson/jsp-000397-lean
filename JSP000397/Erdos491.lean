/-
Copyright 2026 The Formal Conjectures Authors. The theorem statement is
licensed under Apache 2.0 (see LICENSE-Apache-2.0). The proof is new here.
-/

import JSP000397.WirsingCore

open Filter

namespace JSP000397

/-- Wirsing's affirmative answer to Erdős problem 491.
Statement from the Formal Conjectures authors, licensed under Apache 2.0. -/
theorem erdos_491 :
    ∀ (f : ℕ → ℝ), (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
      (∃ C : ℝ, ∀ n : ℕ, |f (n + 1) - f n| < C) →
      ∃ c : ℝ, (fun n : ℕ ↦ f n - c * Real.log n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rintro f hf ⟨C, hC⟩
  exact wirsing hf (C := C) fun n => (hC n).le

end JSP000397
