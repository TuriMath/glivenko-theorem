import Theorems.GlivenkoTheorem.A
import Theorems.GlivenkoTheorem.B

namespace TuriMath.GlivenkoTheorem

open MeasureTheory Filter Topology BoundedContinuousFunction

/-- The characteristic function (Mathlib) agrees with the written-out integral of B. -/
lemma charFun_eq (ν : Measure ℝ) (t : ℝ) :
    charFun ν t = ∫ x, Complex.exp (Complex.I * ((t : ℂ) * (x : ℂ))) ∂ν := by
  rw [charFun_apply_real]
  congr 1; ext x; congr 1; ring

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA μ ν hμ hν hae f hf ⟨C, hC⟩
    have hae' : ∀ᵐ t ∂(volume : Measure ℝ),
        Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun ν t)) := by
      filter_upwards [hae] with t ht
      simpa only [charFun_eq] using ht
    have := hA μ ν hμ hν hae' (BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) (by
      intro x y
      have hx := hC x; have hy := hC y
      rw [Real.dist_eq]
      show |f x - f y| ≤ 2 * C
      rw [abs_le] at *
      constructor <;> linarith [abs_nonneg (f x), abs_nonneg (f y)]))
    simpa using this
  · intro hB μ μ₀ hμ hμ₀ hae f
    refine hB μ μ₀ hμ hμ₀ ?_ f f.continuous ⟨‖f‖, fun x => by
      simpa using f.norm_coe_le_norm x⟩
    filter_upwards [hae] with t ht
    simpa only [charFun_eq] using ht

end TuriMath.GlivenkoTheorem
