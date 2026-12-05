import Mathlib

/-!
# Glivenko's theorem (probability theory), statement A

Formalizer A (Noether), written blind to statement B.
-/

namespace TuriMath.GlivenkoTheorem.A

open MeasureTheory Filter Topology BoundedContinuousFunction

/-- **Glivenko's theorem (probability theory).**

Source (Wikipedia, citing Itô, *Introduction to Probability Theory*, 1984, p. 87):
"if φₙ, n ∈ ℕ, φ are the characteristic functions of some probability distributions μₙ, μ
respectively and φₙ → φ almost everywhere, then μₙ → μ in the sense of probability
distributions."

Mapping, one line per part of the quote:
* "probability distributions μₙ, n ∈ ℕ" — `μ : ℕ → Measure ℝ` with `∀ n, IsProbabilityMeasure (μ n)`;
  ℝ carries its Borel σ-algebra (the setting fixed in the issue).
* "probability distribution μ" — `μ₀ : Measure ℝ` with `IsProbabilityMeasure μ₀`
  (`μ₀`, not `μ`, only because `μ` names the sequence).
* "φₙ, φ are the characteristic functions" — `charFun (μ n)` and `charFun μ₀`, Mathlib's
  `t ↦ ∫ x, exp (⟪x, t⟫ * I)`; on ℝ this is `∫ x, exp (t * x * I)` (checked below).
  φₙ, φ are not separate variables: being the characteristic functions is definitional.
* "φₙ → φ almost everywhere" — `∀ᵐ t ∂volume, Tendsto (fun n ↦ charFun (μ n) t) atTop
  (𝓝 (charFun μ₀ t))`: pointwise convergence off a Lebesgue-null set of `t`.
* "μₙ → μ in the sense of probability distributions" — weak convergence, written out:
  for every bounded continuous `f : ℝ →ᵇ ℝ`, `∫ f dμₙ → ∫ f dμ₀`.
* No other hypotheses (no moments, densities, or continuity assumptions). -/
def Statement : Prop :=
  ∀ (μ : ℕ → Measure ℝ) (μ₀ : Measure ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure μ₀ →
    (∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun μ₀ t))) →
    ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂μ₀))

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: every `μₙ` and `μ₀` equal to the Dirac mass at 0. -/
example : ∃ (μ : ℕ → Measure ℝ) (μ₀ : Measure ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) ∧ IsProbabilityMeasure μ₀ ∧
    (∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun μ₀ t))) :=
  ⟨fun _ ↦ Measure.dirac 0, Measure.dirac 0, fun _ ↦ inferInstance, inferInstance,
    ae_of_all _ fun _ ↦ tendsto_const_nhds⟩

/-- Mathlib's `charFun` on ℝ is the usual `φ(t) = ∫ e^{itx} dμ(x)`. -/
example (ν : Measure ℝ) (t : ℝ) :
    charFun ν t = ∫ x, Complex.exp (t * x * Complex.I) ∂ν :=
  charFun_apply_real t

/-- The hypothesis is genuinely "almost everywhere": it allows a null set of failures,
e.g. the single point `t = 0` has Lebesgue measure zero. -/
example : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton

end TuriMath.GlivenkoTheorem.A
