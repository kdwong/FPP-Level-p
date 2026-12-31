import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallOpposition
import AlgebraicFPP.PlaneExchangeMinimumImage
import AlgebraicFPP.PlaneEndMinimumImage
import AlgebraicFPP.PlaneStandardWallImage
import AlgebraicFPP.PlaneTrialEnd
import AlgebraicFPP.PlaneTrialExchange

/-! Lowest weights in compact coordinates of the last relative factor. -/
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
def EndMinimum (i : Fin r) (R : PairedLines (Fin r × Bool) J) (θ : ℂ)
    (V : Representations.{0} (M (F.H z)))
    (T' : Fin r → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (v : V.V) : Prop :=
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
    PlaneEnd.MinimumWeight T' A₁ K₁ Φ (endAxes e i) θ m i V v

theorem end_minimum {V V' : Representations.{0} (M (F.H z))}
    {f : V ⟶ V'} {i : Fin r} {m : ℕ} {I X : Type} [Fintype I]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (T' : Fin r → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (e : PairedAxes r I) (odd : I ↪ J) (Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (A₁ : AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (K₁ : I → I → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
    (hrank : Fintype.card J + 1 = 4*r + 2*m) (hodd : Fintype.card I + 1 = 2*r + 2*m)
    (he : ∀ k, odd (e k) = R.v k) (hdis : ∀ k t, R.u k ≠ odd t)
    (hE : F.L ((M (F.H z)).inclusion A₁).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a ∈ endAxes e i, ∀ t ∈ endAxes e i, a ≠ t →
      F.L ((M (F.H z)).inclusion (K₁ a t)).val = skewUnit (odd t) (odd a))
    (h : LowestInImage f (EndMinimum (F := F) i R θ V T')) :
    PlaneEnd.LowestAction T' f ((M (F.H z)).inclusion A₁)
      (fun s t ↦ (M (F.H z)).inclusion (K₁ s t)) Φ (endAxes e i) θ m i := by
  apply PlaneEnd.lowest_of_image
  intro U _ _ _ _ a hs hU
  obtain ⟨k,u₁,hk,h₁⟩ := hU
  exact h U hs ⟨k,u₁,hk,m,I,inferInstance,X,inferInstance,inferInstance,inferInstance,e,odd,Φ,A₁,K₁,hrank,hodd,he,hdis,hE,hK,h₁⟩

#print axioms end_minimum
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
