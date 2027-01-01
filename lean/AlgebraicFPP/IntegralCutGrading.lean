import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedContentGrading
import AlgebraicFPP.OrthogonalRootCoarsening
import AlgebraicFPP.OrientedCoarsening
import AlgebraicFPP.PlaneProjectionBetween

set_option Elab.async false
/-! Coarsening the projection while preserving the selected parameter. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true



namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)




variable {X : HC.{0} ρP.pair} {h23 : ABPTV.Theorem23Statement P}
  {μ : CompactType A₀} {w u : C.Weight} {ψ : Module.Dual ℂ Q.C.h}


private theorem projected_of_grading (h : C.SelectedAtProjection X h23 μ w u ψ)
    (f : D.h → Prop)
    (hg : C.Dominant (fun _ ↦ True) u →
      ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
        f (C.atWeight y hy hny).compactGrading)
    (hc : ∀ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      f (C.atWeight y hy hny).compactGrading →
        (C.atWeight y hy hny).ContainsLambdaAParabolic u) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
      (I : ABPTV.BottomLayerInput (C.atWeight y hy hny) X),
      I.lowestType = μ ∧ I.weight = w ∧ I.lambdaA = u ∧
      (C.atWeight y hy hny).fineParameter I h23 = ψ ∧
      f (C.atWeight y hy hny).compactGrading := by
  obtain ⟨y,hy,hny,hg⟩ := hg (C.projection_dominant h).1
  obtain ⟨I,ht,hw,ha,hp⟩ := C.projection_between h y hy hny (hc y hy hny hg)
  exact ⟨y,hy,hny,I,ht,hw,ha,hp,hg⟩
end ClassicalFPP.BottomLayerCartan
namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b

theorem coarse_content_grading (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (c : Ix → ℝ) (u : ℝ → ℝ) (hu : Monotone u) (ho : ∀ x, u (-x) = -u x)
    (he : ∃ i, u (c i) ≠ 0)
    (hd : C.Dominant (fun _ ↦ True) (realCoordinateWeightMap (e₀) c)) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = u (c i) := by
  obtain ⟨i,hi⟩ := he
  have hn : c i ≠ 0 := by
    intro h
    have heq := ho 0
    rw [neg_zero] at heq
    rw [h] at hi
    exact hi (by linarith)
  obtain ⟨z,hz,hzn,hg⟩ := signature_content_grading P hθ D Q C hD s hε hδ c ⟨i,hn⟩ hd
  obtain ⟨y,hy,hny,hy',_⟩ := signature_coarsening P hθ D _ (C.atWeight z hz hzn)
    hD s hε hδ u hu ho ⟨i,by rw [hg]; exact hi⟩
  exact ⟨y,hy,hny,fun j ↦ (hy' j).trans (congrArg u (hg j))⟩

variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P} {ψ : Dual ℂ Q.C.h}

/-- The grading may merge any collection of consecutive equal-content
blocks with the central block. The fine parameter is unchanged. -/
theorem projected_at_cut (hε : ε ≤ 1) (hδ : δ ≤ 1) (w : C.Weight)
    (c : Ix → ℝ) (u : ℝ → ℝ) (hu : Monotone u) (ho : ∀ x, u (-x) = -u x)
    (he : ∃ i, u (c i) ≠ 0)
    (sel : C.SelectedAtProjection X h23 μ w (realCoordinateWeightMap (e₀) c) ψ) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
      (I : ABPTV.BottomLayerInput (C.atWeight y hy hny) X),
      I.lowestType = μ ∧ I.weight = w ∧
      I.lambdaA = realCoordinateWeightMap (e₀) c ∧
      (C.atWeight y hy hny).fineParameter I h23 = ψ ∧
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = u (c i) :=
  C.projected_of_grading sel (fun v ↦ ∀ i, ((e₀) i v).re = u (c i))
    (coarse_content_grading P hθ D Q C hD s hε hδ c u hu ho he)
    (fun y hy hny ↦ coarsened_parabolic P hθ D _ (C.atWeight y hy hny) hD s hε hδ c u hu ho)

#print axioms projected_at_cut
end ClassicalFPP.SectionSix
