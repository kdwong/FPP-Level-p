import AlgebraicFPP.Symplectic.UnitaryCommutant

/-! The joint characters of the normalized sign changes separate the
constituents. No uniqueness of a constituent is required in the hypotheses. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

open UnitaryBlockDatum Matrix

namespace UnitaryMatrixCoordinates.TemperedInduction
open Representations
variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    (T : C.TemperedInduction d) {X : Representations.{0} P} (hX : C.PacketMember d X)

def restriction (k : d.Wall) : X ⟶ X :=
  T.inclusion X hX ≫ T.operator k ≫ T.projection X hX

theorem preserve (k : d.Wall) (x : X.V) :
    linearMap (T.operator k) (linearMap (T.inclusion X hX) x) =
      linearMap (T.inclusion X hX) (linearMap (T.restriction hX k) x) := by
  obtain ⟨s,hs,hl⟩ := hX.2.2
  change _ = linearMap (T.inclusion X hX)
    (linearMap (T.projection X hX) (linearMap (T.operator k) (linearMap (T.inclusion X hX) x)))
  rw [T.character hX s hs hl k,map_smul,T.projection_inclusion,map_smul]

theorem scalar_on_image (k : d.Wall) (c : ℂ) (hc : T.restriction hX k = c • 𝟙 X) (x : X.V) :
    linearMap (T.operator k) (linearMap (T.inclusion X hX) x) = c • linearMap (T.inclusion X hX) x := by
  rw [T.preserve hX,hc,linearMap_smul,LinearMap.smul_apply,linearMap_id,LinearMap.id_apply,map_smul]

theorem separates {Y : Representations.{0} P} (hY : C.PacketMember d Y)
    (h : ∀ k : d.Wall, ∃ c : ℂ, T.restriction hX k = c • 𝟙 X ∧
      T.restriction hY k = c • 𝟙 Y) : Nonempty (X ≅ Y) := by
  refine GeneratesCommutant.iso_of_common_character T.operator T.generated
    (T.inclusion X hX) (T.inclusion Y hY) (T.projection Y hY) (T.injective hX)
    (T.retract Y hY) hX.1 hY.1 ?_
  intro k
  obtain ⟨c,hc,he⟩ := h k
  exact ⟨c,T.scalar_on_image hX k c hc,T.scalar_on_image hY k c he⟩

/-- Derive the individual actions and character separation from the
common image, before making any choice of orientations. -/
def packet : C.TemperedPacket d where
  reflection := T.reflection
  action X h := T.restriction h
  angular := by
    intro Y h s hs hl k
    obtain ⟨f,x,hx,hv,he⟩ := T.line_in_summand h s hs hl k
    refine ⟨(linearMap (T.projection Y h)).comp f,?_,?_⟩
    · rw [LinearMap.comp_apply,← hv,T.projection_inclusion]
      exact hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hv,T.projection_inclusion]
    change linearMap (T.projection Y h) (linearMap (T.operator k) (linearMap (T.inclusion Y h) x)) = _
    rw [hv,he]
  separates := fun _ h _ h' he ↦ T.separates h h' he

end UnitaryMatrixCoordinates.TemperedInduction
end ClassicalFPP
