import ClassicalFPP.SectionFourCentralHalfRootPairModule
import ClassicalFPP.ExternalDiscreteSeriesInduction

/-! The literal embedding of the selected root-space module in the original Lie algebra. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "B" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "S" => centralOriginalHalfRootStableSubmodule s hs hpos μ hμ hlen hform

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Inclusion of the selected root-space module in the original complex Lie algebra. -/
abbrev centralOriginalHalfRootEmbedding :
    (centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).V →ₗ[ℂ] g :=
  (S).inclusion

local notation "E" => centralOriginalHalfRootEmbedding s hs hpos μ hμ hlen hform

theorem centralOriginalHalfRootEmbedding_injective : Function.Injective (E) :=
  Subtype.val_injective

theorem centralOriginalHalfRootEmbedding_range :
    LinearMap.range (E) =
      ⨆ β : (G).cartan.root,
        ⨆ (_ : β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform),
          (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule := by
  letI := (P).adjoint
  change LinearMap.range (S).inclusion = _
  rw [show LinearMap.range (S).inclusion =
      (centralOriginalHalfRootSubcomodule s hs hpos μ hμ hlen hform).toSubmodule
    from Submodule.range_subtype _]
  exact centralOriginalHalfRootSubcomodule_carrier s hs hpos μ hμ hlen hform

theorem centralOriginalHalfRootEmbedding_action
    (H : (G).cartan)
    (v : (centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).V) :
    E ((centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).action H v) =
      ⁅(1 / 2 : ℂ) • (H.val + ((G).thetaCartan H).val), E v⁆ := by
  have h := (S).inclusion_intertwines.1 H v
  change E ((centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).action H v) =
    ⁅centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform H, E v⁆ at h
  rw [centralOriginalCompactAverageLie_apply] at h
  exact h

/-- The selected module carries the coaction obtained by restricting the
original compact adjoint action to the entire common stabilizer. -/
theorem centralOriginalHalfRootEmbedding_coaction :
    ((E).rTensor B).comp
        (centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).coact =
      (corestrictRationalComodule
        (centralOriginalInductionGeometry s hs hpos μ hμ hlen hform).cartanRestriction.toCoalgHom
        (originalSymplecticCartanPair n).algebraicPair.adjoint).coact.comp (E) := by
  have hc :
      (centralOriginalInductionGeometry s hs hpos μ hμ hlen hform).cartanRestriction =
        centralOriginalCommonComplexRestriction s hs μ := by
    change (centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
      (centralOriginalOrdinaryComplexRestriction s hs) = _
    exact centralOriginalCommonOrdinaryComplex_comp s hs μ
  rw [hc]
  have he := (S).inclusion_intertwines.2
  change (corestrictRationalComodule
    (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
    (originalSymplecticCartanPair n).algebraicPair.adjoint).coact.comp (E) =
      ((E).rTensor B).comp
        (centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).coact at he
  exact he.symm

end ClassicalFPP.SectionFour
