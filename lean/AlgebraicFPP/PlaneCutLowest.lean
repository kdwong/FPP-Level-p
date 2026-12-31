import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInducedLowest
import AlgebraicFPP.SpinPlanePosition
import ClassicalFPP.SectionSevenResidualWeights

/-! The initial weight and the discrete degrees for the retained cut. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule TauCeti.Comodule OrdinaryInduction
open SectionFive (tailWeight_antitone CompactEvaluationDetermines)
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

variable {L W V : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V] {Z : TauCeti.Comodule ℂ B L}
  {c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} (R : SpinTorus D E)
  (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)

variable {m : Type} [LieRing m] [LieAlgebra ℂ m] {M : GKCoordinates B m} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M) (U : Representations.{0} M)
  (ξ : PairCharacter N.parabolicData.parabolicPair)
local notation "S₀" => (N.parameterFunctor ξ P.preservesBracket).obj U
local notation "pr₀" => N.parameterEvaluation P.preservesBracket ξ U
local notation "j₀" => N.parabolicData.compact.coordinate

variable {s t : ℕ} {α : Weight s} {β : Weight t} (F : Cut α β)
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)


omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem Cut.initial_rows :
    PlaneRows e.dualBasis (tailWeight α F.size) 0 (F.initial e.dualBasis) := by
  constructor
  · refine ⟨tailWeight_antitone F.even F.size,fun i ↦ .inl ?_⟩
    exact spin_rows_repr e.dualBasis (tailWeight α F.size) 0 (.inl i)
  refine ⟨antitone_const,fun i ↦ .inl ?_⟩
  exact spin_rows_repr e.dualBasis (tailWeight α F.size) 0 (.inr i)

include C in
theorem Cut.lowest (G : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hc : (ξ.value : B) = 1) (he : CompactEvaluationDetermines (S₀) (pr₀))
    (ho : μ.Occurs (S₀).coaction) (hμ : D.IsHighestWeight μ (F.initial e.dualBasis))
    (S : PositiveStrings F.fit e F.degree T (j₀) U.coaction W) :
    D.IsLowest (S₀).coaction μ :=
  lowest_plane_type C F.fit e T N U ξ G hz hc he ho hμ (F.initial_rows e)
    (fun _ ↦ rfl) (fun i ↦ (F.degrees i).2) S

#print axioms Cut.lowest
end ClassicalFPP.SectionSeven
