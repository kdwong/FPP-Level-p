import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.SectionSevenRestriction
import ClassicalFPP.CompactDeformationDetection

/-! The restriction of a compact realization of an algebraic
standard module to its inducing fibre. -/

noncomputable section
open Representation Module Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P} {S : Set.Ici (0 : ℝ) → Representations.{0} P}

local notation "o" => (⟨0, by simp⟩ : Set.Ici (0 : ℝ))
local notation "t" => (⟨1, by simp⟩ : Set.Ici (0 : ℝ))
local notation "𝔤" => ℂ ⊗[ℝ] g

abbrev adjointAt (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (P : GKCoordinates (ℂ ⊗[ℝ] A) (𝔤)) [P.Presentation] : Representation ℂ K (𝔤) :=
  (pointRepresentation P.adjoint).comp κ

/-- Covariance and the infinitesimal evaluation formula on the
common compact realization. -/
def restriction (C : CompactAction κ γ S) :
    Restriction (adjointAt κ P) (compactAt κ (S o)) where
  F := C.F
  ev := C.ev
  separates := C.separates
  ζ := C.ζ
  direction := C.direction
  covariant k x w := by
    change compactAt κ (S o) k (C.π t x w - C.π o x w) = _
    rw [map_sub, C.equivariant, C.equivariant]
    rfl
  evaluation x w := by
    change C.ev (C.π t x w - C.π o x w) = _
    rw [C.evaluation]
    simp

end ClassicalFPP.SectionSeven
