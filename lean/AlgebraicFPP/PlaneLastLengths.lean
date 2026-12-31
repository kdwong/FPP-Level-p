import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLastMinimum
import AlgebraicFPP.PlaneEndLength
import AlgebraicFPP.PlaneExchangeLength

/-! Lowest compact types for the ordinary induction in the last odd block. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace SplitMatrices
variable {F : SplitMatrices P r J}
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

local notation "u" => rationalStabilizerRestriction P.adjoint
local notation "M" => splitLevi P
local notation "G₀" Y:arg => SRV.elementCentralizer Y
local notation "L₁" Y:arg => F.L.comp (G₀ Y).incl
local notation "B₁" Y:arg => rationalStabilizerCoordinate P.adjoint Y
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair} {ν' : PairCharacter N'.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))

open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
open PlaneEnd SpinClifford Axes

/-- A circle of weight $q$ and an odd spin module in an orthogonal
complement of the other planes. The compact generators are specified
in the defining representation, independently of an ambient trial type. -/
def LastLowest (i : Fin r) (R : PairedLines (Fin r × Bool) J) (θ : ℂ)
    (V : Representations.{0} (M (F.H z)))
    (T' : Fin r → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (c₁ : TauCeti.Comodule ℂ (B₁ (F.H z)) Y) : Prop :=
  ∃ (m : ℕ) (I : Type) (_ : Fintype I) (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
    (_ : FiniteDimensional ℂ X) (e : PairedAxes r I) (odd : I ↪ J)
    (Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (A₁ : AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (K₁ : I → I → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z))),
    Fintype.card J + 1 = 4*r + 2*m ∧ Fintype.card I + 1 = 2*r + 2*m ∧
    (∀ k, odd (e k) = R.v k) ∧ (∀ k t, R.u k ≠ odd t) ∧
    F.L ((M (F.H z)).inclusion A₁).val = skewUnit (R.u (i,true)) (R.u (i,false)) ∧
    (∀ a ∈ endAxes e i, ∀ t ∈ endAxes e i, a ≠ t →
      F.L ((M (F.H z)).inclusion (K₁ a t)).val = skewUnit (odd t) (odd a)) ∧
    LeastSpinCharacter T' c₁ V A₁ K₁ Φ (endAxes e i) θ m i

theorem retain_last (i : Fin r) (R : PairedLines (Fin r × Bool) J) (θ : ℂ)
    (V V' : Representations.{0} (M (F.H z)))
    (T' : Fin r → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (hv : PreservesTypes V V' (fun c₁ ↦ LastLowest (F := F) i R θ V T' c₁)) :
    PlaneProjection.Retains V.V V'.V V.coaction V'.coaction (EndMinimum (F := F) i R θ V T') := by
  apply retains_of_types V V' hv
  intro Y _ _ _ _ c₁ p hp v hm hn
  obtain ⟨m,I,fI,X,gX,mX,dX,e,g₁,Φ,A₁,K₁,hJ,hI,ho,hu,hA,hK,h⟩ := hm
  exact ⟨m,I,fI,X,gX,mX,dX,e,g₁,Φ,A₁,K₁,hJ,hI,ho,hu,hA,hK,
    least_spin_character T' c₁ V A₁ K₁ Φ (endAxes e i) θ m i p hp v h hn⟩

#print axioms retain_last
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
