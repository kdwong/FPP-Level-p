import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPositiveRows
import AlgebraicFPP.IntegralFlagImageSeries

/-! The isotypic calculation depends only on the chamber. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

namespace IntegralDatum
variable {s u ε δ n l : ℕ} {R : IntegralDatum} {D : CompactWeightData P}
  {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {X : RationalAction κ α} {Z : RationalAction κ β}

variable (p : Reselection D)

def LargeRowAxes.reselect (C : LargeRowAxes e X β ε) :
    LargeRowAxes (D := p.data) e X β ε where
  B := ⟨C.B.b,C.B.diagonal⟩
  b := C.b
  real := ⟨C.real.size,C.real.plus,C.real.minus,C.real.axis⟩
  rotations := C.rotations
  form := C.form

def SmallRowAxes.reselect (C : SmallRowAxes e α Z δ) :
    SmallRowAxes (D := p.data) e α Z δ where
  B := ⟨C.B.b,C.B.diagonal⟩
  planes := C.planes
  l := C.l
  a := C.a
  real := ⟨C.real.size,C.real.plus,C.real.minus,C.real.axis⟩
  rotations := C.rotations

#print axioms LargeRowAxes.reselect
#print axioms SmallRowAxes.reselect
end IntegralDatum
end ClassicalFPP.SectionSix
