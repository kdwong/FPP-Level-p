import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCutDiscrete
import AlgebraicFPP.PlaneOriginCopy
import AlgebraicFPP.PlaneSourceAngular

/-! The plane coefficient on the chosen component of the inducing Levi group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations


inductive IsCircleSeries {r : ℕ} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {L : Type} [AddCommGroup L] [Module ℂ L] (m : ℕ) (l : Fin r → ℕ)
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ B) (d : TauCeti.Comodule ℂ B L) : Prop where
  | mk {W G : Type} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (δ : Representation ℂ G W) [IsIrreducible δ] (hdim : finrank ℂ W = 2^m)
      (S : CircleStrings l rot d δ) : IsCircleSeries m l rot d

open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1400000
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


variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (D₀ : BottomLayerCartan D Q)
open SplitMatrices


open TauCeti.Comodule
variable {A₁ m : Type} [CommRing A₁] [HopfAlgebra ℂ A₁] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates A₁ m} [M.Presentation] (N₀ : NormalizedData P.pairCoordinates M)
    (Z : Representations.{0} M) (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ A₁)
include D₀ in
theorem Cut.rows_on_fibre (G : PlaneCoordinates D (E₀))
    (j : Fin (rank α β)) (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (hl : ∀ i, 2 ≤ C.degree i)
    (hu : ∀ i, N₀.parabolicData.ambientPair.inclusion (rot i) =
      (2 : ℂ) • (D.h.incl (pairedPlane C.fit (signedAxes (E₀) o) i)).val)
    (hs : IsCircleSeries (zeroLength β - rank α β) C.degree rot Z.coaction)
    (f : letI := planeSource N₀ μ; letI := Z.coaction; Hom ℂ A₁ (Fin μ.dim → ℂ) Z.V)
    (hf : letI := planeSource N₀ μ; letI := Z.coaction; f ≠ 0) :
    StringRows C.degree (fun i ↦ tangentFunctional A₁ (rot i)) (planeSource N₀ μ) Z.coaction := by
  obtain ⟨δ,hdim,S⟩ := hs
  obtain ⟨N,W,hn,hw,⟨U⟩⟩ := C.source_angular_type P hθ D hD o D₀ G j hμ
  rw [← signedAxes_dual] at hμ
  obtain ⟨ha,hb⟩ := C.initial_entries (signedAxes (E₀) o)
  exact strings_of_circles C.fit o P hθ D hD D₀ N W hn hw N₀ Z rot C.degree hμ
    ha hb U hl hdim hu S f hf

#print axioms Cut.rows_on_fibre
end ClassicalFPP.SectionSeven
