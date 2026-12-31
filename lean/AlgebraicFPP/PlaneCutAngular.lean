import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAngularType
import AlgebraicFPP.PlaneActualFrame

/-! The angular type and the two cyclic factors for the exceptional cut. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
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


variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (D₀ : BottomLayerCartan D Q)
open SplitMatrices

include D₀ in
theorem Cut.raised_angular_type (G : PlaneCoordinates D (E₀))
    (j : Fin (rank α β)) (hτ : D.IsHighestWeight μ (C.raised (o.basis (E₀).dualBasis) j))
    (M : MixedFrame C.fit (E₀) o (pairedRows C.fit o) (Q₀)) (hm : M.F.L = (d₀)) :
    ∃ T : Trial M.F (pairedRows C.fit o) μ.action C.degree j Complex.I,
      Fintype.card T.I + 1 = 2*zeroLength β+2 := by
  let _ : NeZero (zeroLength β) := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.castLE C.fit j).isLt)⟩
  rw [←signedAxes_dual] at hτ
  obtain ⟨ha,hb⟩ := C.raised_entries (signedAxes (E₀) o) j
  exact angular_type C.fit o P hθ D hD D₀ G C.degree j hτ ha hb M.F hm

include D₀ in
theorem Cut.source_angular_type (G : PlaneCoordinates D (E₀))
    (j : Fin (rank α β)) (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis))) :
    ∃ (N : CompactRowIndex (Fin 0) (Fin (rank α β)) → CompactRowIndex (Fin 0) (Fin (rank α β)) → P.k)
      (W : CompactRowIndex (Fin 1) (Fin (zeroLength β)) → CompactRowIndex (Fin 1) (Fin (zeroLength β)) → P.k),
      (∀ i j, (d₀) (N i j).val = Axes.skewUnit (.inl j) (.inl i)) ∧
      (∀ i j, (d₀) (W i j).val = Axes.skewUnit (.inr j) (.inr i)) ∧
      Nonempty (CompactFactors (P.compactRationalAction μ.action) N W
        (fun i ↦ N (pairedTop o (i,false)) (pairedTop o (i,true))) C.degree) := by
  let _ : NeZero (zeroLength β) := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.castLE C.fit j).isLt)⟩
  rw [←signedAxes_dual] at hμ
  obtain ⟨ha,hb⟩ := C.initial_entries (signedAxes (E₀) o)
  obtain ⟨N,hn⟩ := even_turns P hθ
  obtain ⟨W,hw⟩ := odd_turns P hθ
  exact ⟨N,W,hn,hw,actual_factors o P hθ D hD D₀ N W hn hw G C.degree hμ ha hb C.fit⟩

#print axioms Cut.raised_angular_type
#print axioms Cut.source_angular_type
end ClassicalFPP.SectionSeven
