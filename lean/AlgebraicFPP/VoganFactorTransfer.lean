import SharedGK.Modules.Basic
import AlgebraicFPP.ResidualSphericalData

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}

/-- The adjoint-type assertion of Dong and Wong, Section 4,
on the complex spherical module in a specified factor. -/
def ComplexAdjointSigns (J : HC.{0} R.pair)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (τ : CompactType A) (F : Factor) : Prop :=
  ∀ i : Fin F.n, 2 < F.ν i.castSucc - F.ν i.succ →
    ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0

/-- The spherical constituent and the inequality of Vogan,
Proposition 10.2(b), after restoration of the distinguished twist.
For complex factors the adjoint assertion is the cited spherical
theorem. For real and quaternionic factors the only data concerning
the parameter are the infinitesimal character and matrix coordinates. -/
inductive VoganFactorTransfer (R : P.Presentation) (X : HC.{0} R.pair)
    (B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ)
    (θ : CompactType A) (F : Factor) : Prop where
  | mk {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
      [FiniteDimensional ℂ l'] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
      {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {Γ' : PairConjugation P'}
      (R' : P'.Presentation) (K : CompactRealization A')
      (hΓ : Γ'.coordinate = CoordinateConjugation.complexification A')
      (J : HC.{0} R'.pair) (τ : CompactType A')
      (H : (inCoordinates (P := P') R' J).InvariantHermitianForm Γ')
      (hJ : Simple J) (hH : H.toForm.Nondegenerate)
      (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
      (hdata : match F.kind with
        | .real => ResidualSphericalData R' Γ' J τ F 1 Matrix.transpose
        | .quaternionic => ResidualSphericalData R' Γ' J τ F 2 Matrix.adjugate
        | .complex _ => ComplexAdjointSigns R' J H τ F)
      (hv : ∀ r, NegativeIndexAtLeast H.toForm J.obj.compactAction (R'.action τ.action) r →
        NegativeIndexAtLeast B.toForm X.obj.compactAction (R.action θ.action) r)

end SectionNine
end ClassicalFPP
