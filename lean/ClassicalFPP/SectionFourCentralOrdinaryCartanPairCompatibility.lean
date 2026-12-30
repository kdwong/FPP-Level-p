import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFourCentralOrdinaryCartanPair
import ClassicalFPP.SectionFourCentralOrdinaryCommonCompactKernel

/-! The actual common Cartan pair and its compact restriction. -/

noncomputable section

open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ)
  {j b : ℕ} (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "T" => centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] T
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "H" => centralCommonCartan s hs
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform

/-- The Cartan-pair tangent inclusion is the restriction of the actual
common compact tangent inclusion. -/
theorem centralOriginalCommonCartanPair_inclusion :
    (H).incl.comp (C).inclusion = (P).inclusion := by
  apply LieHom.ext
  intro D
  rfl

/-- The Cartan-pair adjoint coaction is the restriction of the actual
common compact adjoint coaction. -/
theorem centralOriginalCommonCartanPair_adjoint :
    ((H).incl.toLinearMap.rTensor B).comp (C).adjoint.coact =
      (P).adjoint.coact.comp (H).incl.toLinearMap :=
  letI := (P).adjoint
  (centralOriginalCommonCartanRational s hs μ hlen hform).subtype.map_coact

instance (priority := 100) centralCommonCartanPresentation : (C).Presentation :=
  (centralCommonAmbientPresentation s hs μ).subalgebra (C)
    (centralOriginalCommonCartanPair_inclusion s hs μ hlen hform)
    (centralOriginalCommonCartanPair_adjoint s hs μ hlen hform)

/-- The tangent inclusion of the common Cartan is the original compact
tangent inclusion after restriction to the full common stabilizer. -/
theorem centralOriginalCommonCartanPair_original_inclusion :
    (H).incl.comp (C).inclusion =
      (originalSymplecticCartanPair n).pairCoordinates.inclusion.comp
        (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ)) :=
  centralOriginalCommonCartanPair_inclusion s hs μ hlen hform

/-- The Cartan coaction is the actual original adjoint coaction restricted
to the full common compact stabilizer. -/
theorem centralOriginalCommonCartanPair_original_adjoint :
    ((H).incl.toLinearMap.rTensor B).comp (C).adjoint.coact =
      (corestrictRationalComodule
        (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
        (originalSymplecticCartanPair n).pairCoordinates.adjoint).coact.comp
          (H).incl.toLinearMap :=
  centralOriginalCommonCartanPair_adjoint s hs μ hlen hform

/-- Restriction from the full ordinary compact stabilizer to the common
compact stabilizer is surjective after complexification. -/
theorem centralOriginalCommonOrdinaryComplexRestriction_surjective :
    Function.Surjective (centralOriginalCommonOrdinaryComplexRestriction s hs μ) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
    obtain ⟨y, rfl⟩ := centralOriginalCommonOrdinaryRestriction_surjective s hs μ x
    exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

end ClassicalFPP.SectionFour
