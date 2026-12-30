import AlgebraicFPP.UnitaryLeviIdentification
import AlgebraicFPP.UnitarySimpleAngularIso

/-! The labelled character and angular module under change of split frame. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable {B' D' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [CommRing D'] [HopfAlgebra ℂ D']
  (Q' : C.BlockInductionCoordinates d B' D')

theorem simple_angular_action {J : Representations.{0} Q.leviPair}
    (hJ : J.IsIrreducible) (S : Submodule ℂ J.V)
    (h : ∀ x v, v ∈ S → J.action x v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  apply simple_shifted_of_connected (Z := J) Q.connected hJ (Q.leviShift 0)
  change ∀ x v, v ∈ S → Q.translated 0 J x v ∈ S
  rw [Q.translated_zero]
  exact h

/-- The labelled central characters of the general linear summands
are unaffected by the choice of the split frame. -/
theorem identified_characters {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Q'.levi →ₗ⁅ℂ⁆ Module.End ℂ V) {u : ℝ} (h : Q'.HasBlockCharacter u ρ) :
    Q.HasBlockCharacter u (ρ.comp (Q.identifyLevi Q').toLieHom) := by
  obtain ⟨σ,hs,hσ⟩ := h
  refine ⟨σ,hs,fun k ↦ ?_⟩
  have he : (ρ.comp (Q.identifyLevi Q').toLieHom).comp (Q.blockInclusion σ k hs) =
      ρ.comp (Q'.blockInclusion σ k hs) := by
    apply LieHom.ext
    intro x
    exact congrArg ρ (Q.identified_inclusion Q' σ hs k x)
  dsimp only
  rw [he]
  exact hσ k

/-- Comparison of the angular modules in two possibly different
realizations of the same block datum. -/
theorem identified_angular_equiv {J : Representations.{0} Q.leviPair}
    {W : Representations.{0} Q'.leviPair}
    (hJ : J.IsIrreducible) (hW : W.IsIrreducible)
    (ha : Q.HasAngularLine 0 J.action) (hb : Q'.HasAngularLine 0 W.action)
    (hχ : Q.HasBlockCharacter 0 J.action) (hψ : Q'.HasBlockCharacter 0 W.action) :
    ∃ e : J.V ≃ₗ[ℂ] W.V, ∀ x v,
      e (J.action x v) = W.action (Q.identifyLevi Q' x) (e v) := by
  let τ := W.action.comp (Q.identifyLevi Q').toLieHom
  have hτ : Q.HasAngularLine 0 τ := by
    obtain ⟨v,hv,he⟩ := hb
    exact ⟨v,hv,fun x a b h ↦ he (Q.identifyLevi Q' x) a b h⟩
  refine Q.angular_equiv hχ (Q.identified_characters Q' W.action hψ) ha hτ
    (Q.simple_angular_action hJ) ?_
  intro T hT
  apply Q'.simple_angular_action hW
  intro x v hv
  obtain ⟨y,rfl⟩ := (Q.identifyLevi Q').surjective x
  exact hT y v hv

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
