import AlgebraicFPP.CoverGeneratedMap
import AlgebraicFPP.CoverStageExistence
import AlgebraicFPP.GeneratedCompact
import AlgebraicFPP.GeneratedConnected

/-! Simultaneous compact restriction of two algebraic coverings. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [S : Q.Presentation]
  (F : AlgebraicCover (B := ℂ ⊗[ℝ] B) P Q)
  {D : Type} [CommRing D] [HopfAlgebra ℂ D] (I : InductionStage P D)
open ABPTV CompactFactor
local notation "T" => ℂ ⊗[ℝ] B
variable {C E l : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing E] [HopfAlgebra ℂ E]
  [LieRing l] [LieAlgebra ℂ l] {M : GKCoordinates C l} [M.Presentation]
  (G : AlgebraicCover (B := ℂ ⊗[ℝ] B) M Q) (O : InductionStage M E)

/-- The compact coordinate algebra of the common parabolic. -/
abbrev lowerRing := ℂ ⊗[ℝ] coordinate (A := B)
  (F.directions I : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)))

theorem lower_connected : ∀ z : F.lowerRing I, z*z = z → z = 0 ∨ z = 1 :=
  generated_connected (A := B) (F.directions I : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)))

/-- Matching compact directions and matching parabolics suffice to
construct both covers of the induction stages. -/
theorem common_stage [Algebra.FiniteType ℂ (T)] (K : CompactRealization B)
    (hc : ∀ z : T, z*z = z → z = 0 ∨ z = 1)
    (hd : ∀ z : D, z*z = z → z = 0 ∨ z = 1)
    (he : ∀ z : E, z*z = z → z = 0 ∨ z = 1)
    (hr : Function.Surjective I.compact.coordinate)
    (ht : Function.Surjective O.compact.coordinate)
    (hs : ∀ X ∈ F.directions I, (CoordinateConjugation.complexification B).tangent X ∈ F.directions I)
    (hu : F.directions I = G.directions O)
    (hp : ∀ x, F.lie x ∈ I.parabolic ↔ G.lie x ∈ O.parabolic) :
    ∃ (J : InductionStage Q (F.lowerRing I)) (b : StageCover I J) (c : StageCover O J),
      b.F = F ∧ c.F = G := by
  let U := F.directions I
  let u : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) := U
  let V := compact K u
  let r := restrict (A := B) u
  obtain ⟨s,si,se⟩ := F.generated_map I U hc hd hr rfl hs
  obtain ⟨t,ti,te⟩ := G.generated_map O U hc he ht hu hs
  have h := F.lower_connected I
  obtain ⟨J,hJ,hq⟩ := F.exists_stage I r (restrict_surjective (A := B) u) V.algebraicPoints
    V.linearlyReductive h s se
  obtain ⟨b,hb⟩ := F.stage_cover I J s si (by rw [hJ]; exact se) hq h
  obtain ⟨c,hc'⟩ := G.stage_cover O J t ti (by rw [hJ]; exact te)
    (fun x ↦ (hq x).trans (hp x)) h
  exact ⟨J,b,c,hb,hc'⟩

end AlgebraicCover

end ClassicalFPP
