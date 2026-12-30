import AlgebraicFPP.UnitaryInflatedHeight
import AlgebraicFPP.UnitaryDiagonalCharacter
import AlgebraicFPP.CompactEigenLift

/-! Matching the prescribed coefficient with the normalized angular line. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

/-- Equality on diagonal directions determines the character on the
entire compact tangent algebra. The matching vector is the image of
the angular generator under the normalized inflation. -/
theorem match_angular_line
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hU : Q.IsNormalizedInflation Z U) {v : Z.V} (hv : v ≠ 0)
    (hχ : Z.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x.val)) v)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V) (u : V)
    (hu : ∀ T, ∃ c : ℂ, ρ T u = c • u)
    (hd : ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
      ρ T u = (d.angularTrace 0 (diagonal b) + d.radicalSum b) • u) :
    ∃ w : U.V, w ≠ 0 ∧ ∀ T, ∃ c : ℂ, ρ T u = c • u ∧
      U.action (Q.parabolicPair.inclusion T) w = c • w := by
  obtain ⟨e,he,_⟩ := hU
  let L := C.lie.toLieHom.comp Q.ambientPair.inclusion
  have hi : Function.Injective L :=
    fun _ _ h ↦ Q.ambientPairPresentation.injective (C.lie.injective h)
  let χ (T) := d.angularTrace 0 (L T) +
    LinearMap.trace ℂ Q.radical (Q.radicalAction (Q.parabolicPair.inclusion T))
  have hT (T) : U.action (Q.parabolicPair.inclusion T) (e v) = χ T • e v := by
    have h : C.lie (Q.leviPair.inclusion T).val = L T :=
      congrArg C.lie (DFunLike.congr_fun Q.levi_inclusion.1 T)
    rw [he,Q.projection_tangent,hχ _ ⟨T,rfl⟩]
    dsimp only
    rw [h,← add_smul,map_smul]
  refine ⟨e v,fun h ↦ hv (e.injective (h.trans (map_zero _).symm)),?_⟩
  intro T
  obtain ⟨S,hs⟩ := Q.block_diagonal (L T).diag
  have h₁ := DiagonalCharacter.diagonal_action L hi Q.block_diagonal ρ u hu T S hs
  have h₂ := DiagonalCharacter.diagonal_action L hi Q.block_diagonal
    (U.action.comp Q.parabolicPair.inclusion) (e v) (fun t ↦ ⟨χ t,hT t⟩) T S hs
  refine ⟨χ S,?_,h₂.trans (hT S)⟩
  rw [h₁,hd S _ hs]
  change _ = (d.angularTrace 0 (C.lie (Q.ambientPair.inclusion S)) +
    LinearMap.trace ℂ Q.radical (Q.radicalAction (Q.parabolicPair.inclusion S))) • u
  rw [Q.tangent_radical_trace S _ hs,hs]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
