import LeanMalliavinCalculus.Gaussian.Isonormal

namespace ProbabilityTheory

structure CylindricalData
    (H : Type*)
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  n : ℕ
  directions : Fin n → H
  function : (Fin n → ℝ) → ℝ

structure SmoothCylindricalData
    (H : Type*)
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    extends CylindricalData H where
  smooth : ContDiff ℝ (⊤ : ℕ∞) function

namespace CylindricalData

variable
    {Ω H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]

def toRandomVariable
    (data : CylindricalData H)
    (W : H → Ω → ℝ) :
    Ω → ℝ :=
  fun ω => data.function (fun i => W (data.directions i) ω)

@[simp]
theorem toRandomVariable_apply
    (data : CylindricalData H)
    (W : H → Ω → ℝ)
    (ω : Ω) :
    data.toRandomVariable W ω =
      data.function (fun i => W (data.directions i) ω) :=
  rfl

end CylindricalData

namespace SmoothCylindricalData

variable
    {Ω H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]

def toRandomVariable
    (data : SmoothCylindricalData H)
    (W : H → Ω → ℝ) :
    Ω → ℝ :=
  data.toCylindricalData.toRandomVariable W

@[simp]
theorem toRandomVariable_apply
    (data : SmoothCylindricalData H)
    (W : H → Ω → ℝ)
    (ω : Ω) :
    data.toRandomVariable W ω =
      data.function (fun i => W (data.directions i) ω) :=
  rfl

end SmoothCylindricalData

namespace CylindricalData

variable
    {Ω H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]

def coordinateMap
    (data : CylindricalData H)
    (W : H → Ω → ℝ) :
    Ω → (Fin data.n → ℝ) :=
  fun ω i => W (data.directions i) ω

@[simp]
theorem coordinateMap_apply
    (data : CylindricalData H)
    (W : H → Ω → ℝ)
    (ω : Ω)
    (i : Fin data.n) :
    data.coordinateMap W ω i = W (data.directions i) ω :=
  rfl

theorem toRandomVariable_eq_comp
    (data : CylindricalData H)
    (W : H → Ω → ℝ) :
    data.toRandomVariable W = data.function ∘ data.coordinateMap W :=
  rfl

end CylindricalData

namespace SmoothCylindricalData

variable
    {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]

noncomputable def finiteDerivative
    (data : SmoothCylindricalData H) :
    (Fin data.n → ℝ) →
      ((Fin data.n → ℝ) →L[ℝ] ℝ) :=
  fderiv ℝ data.function

noncomputable def partialDerivative
    (data : SmoothCylindricalData H)
    (x : Fin data.n → ℝ)
    (i : Fin data.n) :
    ℝ :=
  data.finiteDerivative x (fun j => if j = i then 1 else 0)

end SmoothCylindricalData

end ProbabilityTheory
