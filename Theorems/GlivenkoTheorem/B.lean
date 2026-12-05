import Mathlib

/-!
# Glivenko's theorem (probability theory): statement B (Gauss)

Source (Wikipedia, "Glivenko's theorem (probability theory)", citing K. Itô,
*Introduction to Probability Theory*, CUP 1984, p. 87):

> if φₙ, n ∈ ℕ, φ are the characteristic functions of some probability distributions μₙ, μ
> respectively and φₙ → φ almost everywhere, then μₙ → μ in the sense of probability distributions.

Line-by-line mapping (deliberately elementary: plain `Measure ℝ`, written-out integrals, no
`charFun`, no `ProbabilityMeasure` topology):

* "probability distributions μₙ, μ" ↦ `μ : ℕ → Measure ℝ`, `ν : Measure ℝ` on the Borel line,
  with `IsProbabilityMeasure (μ n)` for every `n` and `IsProbabilityMeasure ν`.
* "φₙ, φ are the characteristic functions" ↦ φₙ(t) is written out as
  `∫ x, Complex.exp (Complex.I * (t * x)) ∂(μ n)` and φ(t) as the same integral against `ν`
  (φ(t) = ∫ e^{itx} dμ(x), the convention in the issue notes).
* "φₙ → φ almost everywhere" ↦ `∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), Tendsto (φₙ t) atTop (𝓝 (φ t))`,
  i.e. the set of `t` where convergence fails is Lebesgue-null.
* "μₙ → μ in the sense of probability distributions" ↦ weak convergence written out:
  for every continuous `f : ℝ → ℝ` with `|f x| ≤ C` for all `x`,
  `∫ f dμₙ → ∫ f dν`.
* No other hypotheses.
-/

namespace TuriMath.GlivenkoTheorem.B

open MeasureTheory Filter Topology

/-- Glivenko's theorem: a.e. convergence of characteristic functions implies weak convergence. -/
def Statement : Prop :=
  ∀ (μ : ℕ → Measure ℝ) (ν : Measure ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
    (∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
      Tendsto (fun n => ∫ x, Complex.exp (Complex.I * ((t : ℂ) * (x : ℂ))) ∂(μ n)) atTop
        (𝓝 (∫ x, Complex.exp (Complex.I * ((t : ℂ) * (x : ℂ))) ∂ν))) →
    ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂ν))

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- Take μₙ = ν = δ₀ for every n. All probability hypotheses hold, and the a.e. convergence
hypothesis holds (the sequence of characteristic functions is constant). -/
example :
    (∀ _n : ℕ, IsProbabilityMeasure (Measure.dirac (0 : ℝ))) ∧
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧
    (∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
      Tendsto (fun _n : ℕ => ∫ x, Complex.exp (Complex.I * ((t : ℂ) * (x : ℂ)))
          ∂(Measure.dirac (0 : ℝ))) atTop
        (𝓝 (∫ x, Complex.exp (Complex.I * ((t : ℂ) * (x : ℂ))) ∂(Measure.dirac (0 : ℝ))))) := by
  refine ⟨fun _ => inferInstance, inferInstance, ?_⟩
  exact ae_of_all _ fun _ => tendsto_const_nhds

/-- A non-trivial bounded continuous test function exists: `f = cos` with `C = 1`. -/
example : Continuous Real.cos ∧ ∃ C : ℝ, ∀ x, |Real.cos x| ≤ C :=
  ⟨Real.continuous_cos, 1, fun x => Real.abs_cos_le_one x⟩

/-! ## Concrete checks -/

/-- φ for δ₀ is identically 1: at t = 5 the integral ∫ e^{i·5·x} dδ₀(x) = e⁰ = 1. -/
example : ∫ x, Complex.exp (Complex.I * (((5 : ℝ) : ℂ) * (x : ℂ))) ∂(Measure.dirac (0 : ℝ)) = 1 := by
  simp

/-- φ for δ₂ at t = 3 is e^{6i}: ∫ e^{i·3·x} dδ₂(x) = e^{i·3·2}. -/
example : ∫ x, Complex.exp (Complex.I * (((3 : ℝ) : ℂ) * (x : ℂ))) ∂(Measure.dirac (2 : ℝ))
    = Complex.exp (Complex.I * 6) := by
  rw [integral_dirac]
  push_cast
  ring_nf

/-- The conclusion's integrals on a point mass: ∫ cos dδ₀ = cos 0 = 1. -/
example : ∫ x, Real.cos x ∂(Measure.dirac (0 : ℝ)) = 1 := by
  simp

/-- For μₙ = δ_{1/(n+1)}, φₙ(t) = e^{it/(n+1)}; at t = 0 every term is exactly 1 = φ(0) for δ₀. -/
example (n : ℕ) :
    ∫ x, Complex.exp (Complex.I * (((0 : ℝ) : ℂ) * (x : ℂ))) ∂(Measure.dirac (1 / ((n : ℝ) + 1))) = 1 := by
  simp

end TuriMath.GlivenkoTheorem.B
