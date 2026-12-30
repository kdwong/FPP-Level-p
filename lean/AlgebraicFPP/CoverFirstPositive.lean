import AlgebraicFPP.CompactLeviPositiveMap
import AlgebraicFPP.LeviExterior
import AlgebraicFPP.CoverTangentProjection

/-! The first compact projection preserves positive root spaces. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [ρP : P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (D₁ : CompactWeightData P₁)
  {g₂ : Type} [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {γ₁ : PairConjugation P₁.pairCoordinates} {Γ : PairConjugation Q.leviPair}
  {J : Representations.{0} P₁.pairCoordinates} {W : Representations.{0} P₂}
  {Z : Representations.{0} Q.leviPair}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)

theorem LeviCover.first_positive
    (r : D.h →ₗ[ℂ] D₁.h) (hD : D₁.HasKillingNorm)
    (hr : r D.positiveElement = D₁.positiveElement)
    (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₂ : Function.Injective P₂.inclusion)
    (hc : ∀ H, (M.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).1 = (r H).val.val)
    (Y : 𝔨) (hy : Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
    ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
      (M.map.lie.symm (Q.leviPair.inclusion Y)).1 = y.val.val := by
  let V := M.compactLift C h₁ h₂ P₁.injective_inclusion i₂
  have hV : ∀ Y, coordinateTangentMap M.map.coordinates (V Y) = Y :=
    M.compactLift_right C h₁ h₂ P₁.injective_inclusion i₂
  let f := (pr₁).comp V
  let ρ := P₁.compactTangentEquiv.symm.toLieHom.comp f
  have he (X : 𝔨) : (ρ X).val = (M.map.lie.symm (Q.leviPair.inclusion X)).1 := by
    have hf : P₁.compactTangentEquiv (ρ X) = f X := P₁.compactTangentEquiv.apply_symm_apply _
    exact (P₁.compactTangentEquiv_inclusion (ρ X)).symm.trans
      ((congrArg P₁.inclusion hf).trans (M.tangent_projections _ _ (hV X)).1)
  have hρ : ρ (C.tangent D.positiveElement) = D₁.positiveElement.val :=
    Subtype.ext (((he _).trans (hc _)).trans (congrArg (fun H : D₁.h ↦ H.val.val) hr))
  have hY := C.positive_map_of_dominant hD ρ D₁.positiveElement hρ
    (fun _ h ↦ h) Y hy
  exact ⟨⟨ρ Y,hY⟩,(he Y).symm⟩

end ClassicalFPP.SectionSeven
