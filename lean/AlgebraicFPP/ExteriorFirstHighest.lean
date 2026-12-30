import AlgebraicFPP.LeviExterior
import AlgebraicFPP.CompactTranslation
import AlgebraicFPP.TangentHighestEquiv
import ClassicalFPP.ProductCoordinateTangentEquiv

/-! The first differential of a Levi covering and its highest weight. -/
noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {η ν : Dual ℂ D.h}

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)

local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing
namespace SectionSeven.LeviCover

variable (L : LeviCover Γ γ₁ γ₂ Z J W)
  (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
  (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
  (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion)

theorem compactFirst_surjective :
    Function.Surjective ((pr₁).comp (L.compactLift C h₁ h₂ i₁ i₂)) := by
  let t := coordinateTangentMap L.map.coordinates
  have hi : Function.Injective t := (L.map.tangent_bijective C.leviPoints C.leviConnected
    (product_connected L.map.points h₁ h₂) (product_inclusion_injective i₁ i₂)).1
  intro U
  let E := productCoordinateTangentEquiv A₁ A₂
  let X := E.symm (U,0)
  have he : L.compactLift C h₁ h₂ i₁ i₂ (t X) = X :=
    hi (L.compactLift_right C h₁ h₂ i₁ i₂ (t X))
  refine ⟨t X,?_⟩
  change pr₁ (L.compactLift C h₁ h₂ i₁ i₂ (t X)) = U
  rw [he]
  exact congrArg Prod.fst (E.apply_symm_apply (U,0))

end SectionSeven.LeviCover

namespace ExteriorCartan

set_option maxHeartbeats 850000 in
private theorem lifted_highest (C : BottomLayerCartan D Q)
    {φ : B →ₐc[ℂ] (Bprod)} (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (τ : CompactType A₁) {σ : CompactType A₂}
    (E : ExteriorCartan C φ σ η) (hE : ∀ Z, E.lift Z = R Z) :
    ∃ μ, C.TangentHighest ((compactAction τ).comp ((pr₁).comp R)) μ ∧ E.FirstHighest τ μ := by
  letI := τ.action
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨μ,x,hx,hd,hu⟩ := C.exists_highest_of_differential
    ((compactAction τ).comp ((pr₁).comp R))
  have hf : E.FirstHighest τ μ := by
    refine ⟨x,hx,?_,?_⟩
    · intro H
      rw [hE]
      exact hd H
    intro Z hZ
    rw [hE]
    exact hu Z hZ
  exact ⟨μ,⟨x,hx,hd,hu⟩,hf⟩

set_option maxHeartbeats 750000 in
/-- A tensor decomposition determines the first highest weight by subtraction
of the complementary highest weight. -/
theorem first_tangent (C : BottomLayerCartan D Q)
    {φ : B →ₐc[ℂ] (Bprod)} (R : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (hi : Function.Injective φ) (T : LeviCompactType B)
    (hT : C.IsLeviHighestWeight T η)
    {τ : CompactType A₁} {σ : CompactType A₂}
    (h₀ : IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi T))
    (E : ExteriorCartan C φ σ (η - ν)) (hE : ∀ Z, E.lift Z = R Z) :
    C.TangentHighest ((compactAction τ).comp ((pr₁).comp R)) ν := by
  obtain ⟨μ,hμ,hf⟩ := lifted_highest C R τ E hE
  have he := C.leviHighestWeight_unique T (E.tensor_highest hf hi T h₀) hT
  have hm : μ = ν := (eq_sub_of_add_eq he).trans (sub_sub_cancel η ν)
  rw [← hm]
  exact hμ

end ExteriorCartan
end ClassicalFPP
