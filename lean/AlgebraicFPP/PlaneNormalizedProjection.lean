import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCutParabolic
import AlgebraicFPP.PlaneProjectionBetween
import AlgebraicFPP.OrientedContentGrading
import AlgebraicFPP.OrientedCoarsening

/-! A grading with the prescribed content coordinates and the original fine parameter. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)

variable (s : PlaneSigns a b 0 1)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}
  {μ : CompactType A₀} {h23 : ABPTV.Theorem23Statement P} {ψ : Dual ℂ Q.C.h}
local notation "ct" => fun i : Fin a ⊕ Fin b ↦ SectionSeven.contents α β 0 1 (.inl i)


theorem normalized_projected_input
    (sel : C.SelectedAtProjection X h23 μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (ct)) ψ)
    (hp : ∀ i, 0 < SectionSeven.contents α β 0 1 i) (i : Ix) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
      (I : ABPTV.BottomLayerInput (C.atWeight y hy hny) X),
      I.lowestType = μ ∧ I.weight = spinRows (e₀) α β ∧
      I.lambdaA = realCoordinateWeightMap (e₀) (ct) ∧
      (C.atWeight y hy hny).fineParameter I h23 = ψ ∧
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = (ct) i := by
  exact (signature_content_grading P hθ D Q C hD s (by decide) (by decide) (ct)
      ⟨i,(hp (.inl i)).ne'⟩ (C.projection_dominant sel).1).elim fun y e ↦
    e.elim fun hy e ↦ e.elim fun hny hg ↦
    let hc := coarsened_parabolic P hθ D (C.projectedParameterParabolic y hy hny)
      (C.atWeight y hy hny) hD s (by decide) (by decide) (ct) id monotone_id (fun _ ↦ rfl) hg
    (C.projection_between sel y hy hny hc).elim fun I hi ↦
      ⟨y,hy,hny,I,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hg⟩

#print axioms normalized_projected_input
end ClassicalFPP.SectionSix
