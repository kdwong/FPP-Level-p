import AlgebraicFPP.Main
import AlgebraicFPP.HCInflation

/-! Inflation in Lemma 10.1 on the given Harish–Chandra objects and their forms. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g}

namespace Inflation

variable (p : Inflation A B) (R : P.pairCoordinates.Presentation)
  (S : (p.upstairs P).pairCoordinates.Presentation) (X : HC.{0} R.pair)

/-- Invariance and nondegeneracy are retained without any hypothesis
of surjectivity on the real points of the compact group. -/
theorem jointForm (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn R X H) :
    HermitianOn S (p.inflate R S X) H := by
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  let b := (invariantFormEquiv R X).symm ⟨H,hH.2.1⟩
  let Z := p.inflate R S X
  exact ⟨Z.obj.isHC_iff.mp Z.property,
    (invariantFormEquiv S Z (p.form R S X b)).property, hH.2.2⟩

end Inflation
end ClassicalFPP.ABPTV
