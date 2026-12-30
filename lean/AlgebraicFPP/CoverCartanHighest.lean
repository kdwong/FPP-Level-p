import AlgebraicFPP.CoverCartanTangent
import AlgebraicFPP.CoverTangentProjection
import AlgebraicFPP.LeviCompactFactors
import AlgebraicFPP.LeviExterior

/-! A highest weight on a real Levi covering. -/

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
  (k : SectionFive.CompactRealization γ₁) (m : SectionFive.CompactRealization γ₂)

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)

include k m in
/-- The first summand contains a compact type of the prescribed weight.
The second summand provides the exterior vector for all subsequent
changes of the first compact type. -/
theorem LeviCover.first_cartan_highest
    (θ : LeviCompactType B) (ho : θ.Occurs Z.coaction)
    (η : Dual ℂ D.h) (hη : C.IsLeviHighestWeight θ η)
    (r : D.h →ₗ[ℂ] D₁.h) (ν : Dual ℂ D₁.h)
    (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₂ : Function.Injective P₂.inclusion)
    (hc : ∀ H, (M.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).1 = (r H).val.val)
    (hp : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
        (M.map.lie.symm (Q.leviPair.inclusion Y)).1 = y.val.val)
    {ι : Type} (b : Basis ι ℂ D₁.h)
    (hw : ∀ i, ∃ H, r H = b i ∧
      (M.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).2 = 0 ∧ η H = ν (b i)) :
    (∃ τ : CompactType A₁, τ.Occurs J.coaction ∧ D₁.IsHighestWeight τ ν) ∧
    ∃ σ : CompactType A₂, σ.Occurs W.coaction ∧ Nonempty (CoverCartan C D₁ M.map.coordinates r σ (η - ν.comp r)) := by
  let V := M.compactLift C h₁ h₂ P₁.injective_inclusion i₂
  have hV : ∀ Y, coordinateTangentMap M.map.coordinates (V Y) = Y :=
    M.compactLift_right C h₁ h₂ P₁.injective_inclusion i₂
  obtain ⟨τ,σ,ht,hτ,hσ⟩ := M.compact_factors k m θ ho
  obtain ⟨ξ,hξ⟩ := D₁.exists_highestWeight τ
  have hv (H : D.h) : pr₁ (V (C.tangent H)) = P₁.compactTangentEquiv (r H).val := by
    apply P₁.injective_inclusion
    exact ((M.tangent_projections _ _ (hV _)).1.trans (hc H)).trans
      (P₁.compactTangentEquiv_inclusion _).symm
  have hy (Y : 𝔨) (hY : Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
      ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
        pr₁ (V Y) = P₁.compactTangentEquiv y.val := by
    obtain ⟨y,he⟩ := hp Y hY
    exact ⟨y,P₁.injective_inclusion (((M.tangent_projections _ _ (hV _)).1.trans he).trans
      (P₁.compactTangentEquiv_inclusion _).symm)⟩
  obtain ⟨a,⟨S⟩,ha⟩ := CoverCartan.of_tangent (φ := M.map.coordinates) C D₁ r σ V hV hv hy
  have he := C.leviHighestWeight_unique θ hη (S.tensor_highest hξ M.map.injective θ ht)
  have h : ξ = ν := by
    apply b.ext
    intro i
    obtain ⟨H,hr,hz,hH⟩ := hw i
    have h₀ : a H = 0 := ha H (i₂ (by
      rw [map_zero]
      exact (M.tangent_projections _ _ (hV _)).2.trans hz))
    rw [he,LinearMap.add_apply,LinearMap.comp_apply,hr,h₀,add_zero] at hH
    exact hH
  subst ξ
  have hs : a = η - ν.comp r := by rw [he,add_sub_cancel_left]
  subst a
  exact ⟨⟨τ,hτ,hξ⟩,σ,hσ,⟨S⟩⟩

end ClassicalFPP.SectionSeven
