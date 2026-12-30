import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.OrthogonalComponentPlacement
import AlgebraicFPP.OrthogonalIntervalSelection
import AlgebraicFPP.UnitaryPlaneWeights
import AlgebraicFPP.UnitaryFactorSelection
import AlgebraicFPP.UnitaryProjection

/-! Bottom-layer placement for a selected unitary component on either
weight lattice. The Hermitian form on the first factor is induced
from the given ambient representation. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionThree SectionFour SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
  {A₁ g₁ A₂ g₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [M.Presentation]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation]
  {γ₁ : PairConjugation M} {γ₂ : PairConjugation N}
  {Y : Representations.{0} M} {W : Representations.{0} N}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
  (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)

include hg hα hβ in
omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem chosen_interval_placement
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing Y W)
    (k₁ : CompactRealization γ₁) (k₂ : CompactRealization γ₂)
    (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
    (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
    (i₁ : Function.Injective M.inclusion) (i₂ : Function.Injective N.inclusion)
    (irr : W.IsIrreducible)
    (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hL : LiePlaneFactors C L.map.lie (e₀) R.top R.bottom)
    (hm : UnitaryPlaneMatrices C (fun X ↦ f (L.map.lie.symm X).1) (e₀) R.top R.bottom)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ)
    (hR : R.Matches d (U.siteOffset u)) (sel : UnitaryFactorSelection γ₁ f u d hd Y) :
    ∃ F : UnitarySignatureContext M p q, F.ChainSigns ∧
      (∃ H, F.Normalized d H) ∧ R.Placed (e₀) X μ I.weight h23 d hd F := by
  let Z := I.selectedLevi h23
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp hH
  obtain ⟨F,L',he,real₁,hw,hF,H,hN⟩ := sel.on_cover k₁ L Z.irreducible b hb
  have hL' : LiePlaneFactors C L'.map.lie (e₀) R.top R.bottom := by rw [he]; exact hL
  have hm' : UnitaryPlaneMatrices C (fun X ↦ f (L'.map.lie.symm X).1) (e₀) R.top R.bottom := by
    rw [he]
    exact hm
  have hp := selected_interval_projection P hθ D Q C hD s I h23 U hα hβ
    hR.top hR.bottom h₁ h₂ hg (L'.planes C hc₁ hc₂ i₁ i₂ hL')
  rw [U.character_offset] at hp
  obtain ⟨σ,occ,S,_⟩ := L'.exterior C hc₁ hc₂ i₁ i₂ real₁ k₂
    Z.lowestType Z.lowest.1 Z.lowest.2.1 hp
  have htype := L'.translated_unitary_weights C f hm' S (F := F) u hw
  refine ⟨F,hF,⟨H,hN⟩,real₁,?_⟩
  intro a i j ht ho
  have h₀ := htype d.lowestWeight hd.2.2.2.2.2.2
  have hτ := htype (d.lowestWeight.shift a i j) ht
  obtain ⟨_,ho₀,_⟩ := hN.2.1
  have h := ExteriorCartan.covered_position (h23 := h23) I hμ rfl real₁ k₂ irr
    occ L' S h₀ hτ ho₀ ho
  rwa [add_sub_add_right_eq_sub] at h

end ClassicalFPP.SectionSix
