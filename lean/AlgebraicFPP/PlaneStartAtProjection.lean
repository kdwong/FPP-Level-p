import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCartanCorrespondence

/-! The discrete coefficient and the ordinary standard module in the chosen chamber. -/
set_option maxRecDepth 3072
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace ClassicalFPP.SectionSeven
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K] [MeasurableSpace K.K] [BorelSpace K.K]
  (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
  {v : FullIndex s t 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
  (Y : HC.{0} ρ.pair) {μ : CompactType A}

local notation "E₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P D hθ hD)
local notation "Q₀" => orthogonalSignatureMatrix (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "d₀" => signatureMatrices (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "g₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))



open SplitMatrices SignedOrder
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

include hpos hc hp K in
theorem Cut.start_at_projection (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (hr : P.AdjointDefinedOverReal) (hy : Simple Y) (hg : T.Genuine Y)
    (U : RestrictedModule (ℂ ⊗[ℝ] (g₀))) (hm : U.IsMultiple (ABPTV.inCoordinates ρ Y))
    (w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ)
    (pair : ProjectedPair o U C.tailCentre w) (hw : C.Realizes x w)
    (hsv : OrdinaryPlaneCorrespondence) :
    C.StartsInPlanes P hθ D hD o Y x := by
  have ht := hw.support
  have he : zeroLength β - rank α β = multiplicity α β := by have := ht.size; omega
  have hcayley := ht.cartan
  rw [← he] at hcayley
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.pairCoordinates.inclusion.toLinearMap ρ.injective
  have hir := (ABPTV.inCoordinates_simple ρ Y).mp hy
  intro M hM a pc G hG hpr
  have c := hsv C.fit P hθ D hD hpos hc hp K o hr hn T Y hy hg U hm C.tailCentre w pair
    (fun i ↦ centre (C.degree i)) x ht.1 ht.2.1 hcayley M hM a G hG hpr
  obtain ⟨k,hk,Z,hZ,hd,d,ho,hs⟩ := c
  rw [centre_degree_unique hk] at hd
  exact ⟨Z,hZ,hd,d,ho,U.subquotient _ _ hc hir hm hs⟩

#print axioms Cut.start_at_projection
end ClassicalFPP.SectionSeven
