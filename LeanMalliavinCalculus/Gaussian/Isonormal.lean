import Mathlib

open MeasureTheory

namespace ProbabilityTheory

/-- A process is centered when each of its random variables has expectation zero. -/
def IsCenteredProcess
    {Ω T : Type*}
    [MeasurableSpace Ω]
    (X : T → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ t, ∫ ω, X t ω ∂P = 0

/--
An isonormal Gaussian process over a real Hilbert space `H`.

It is a centered Gaussian process whose covariance is the inner product on `H`.
-/
structure IsIsonormalGaussianProcess
    {Ω H : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (W : H → Ω → ℝ)
    (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess W P
  centered : IsCenteredProcess W P
  covariance_eq_inner :
    ∀ h g, covariance (W h) (W g) P = inner ℝ h g

namespace IsIsonormalGaussianProcess

variable
    {Ω H : Type*}
    [MeasurableSpace Ω]
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {W : H → Ω → ℝ}
    {P : Measure Ω}

/-- Every random variable in an isonormal Gaussian process has mean zero. -/
theorem integral_eq_zero
    (hW : IsIsonormalGaussianProcess W P)
    (h : H) :
    ∫ ω, W h ω ∂P = 0 :=
  hW.centered h

/-- The covariance of `W h` and `W g` is the inner product of `h` and `g`. -/
theorem covariance_apply
    (hW : IsIsonormalGaussianProcess W P)
    (h g : H) :
    covariance (W h) (W g) P = inner ℝ h g :=
  hW.covariance_eq_inner h g

end IsIsonormalGaussianProcess


end ProbabilityTheory
