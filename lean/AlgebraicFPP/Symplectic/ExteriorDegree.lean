import AlgebraicFPP.Symplectic.ExteriorRadicalRange
import AlgebraicFPP.Symplectic.ProductCompactRange

/-! The relative middle degree is the middle degree of the first factor. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I g h C D₀ n l : Type}
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  {X : GKCoordinates C n} [X.Presentation] {L : GKCoordinates D₀ l} [L.Presentation]
  {N : RelativeNormalizedInductionData X L}
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [D : S.Presentation]
  {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S)
local notation "Tl" => productPairCoordinates Q.leviPair S
local notation "j" => productParabolicEquiv Q.q (p₂)

namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)

theorem first_compact (x : G) :
    d.first x ∈ LinearMap.range X.inclusion.toLinearMap ↔ x ∈ P.k := by
  rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
  exact (d.full.inclusion_range (x,0)).trans (product_left_inclusion_range P.pairCoordinates S x)

include d in
theorem degree : N.degree = Q.degree := by
  let W := (Q.u ⊓ P.k).toSubmodule
  have hm : W.map d.first =
      LinearMap.range N.radicalEmbedding ⊓ LinearMap.range X.inclusion.toLinearMap := by
    rw [d.radical_range]
    apply le_antisymm
    · rintro _ ⟨x,⟨hx,hk⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(d.first_compact x).mpr hk⟩
    · rintro _ ⟨⟨x,hx,rfl⟩,hk⟩
      exact ⟨x,⟨hx,(d.first_compact x).mp hk⟩,rfl⟩
  exact ((Submodule.equivMapOfInjective d.first d.first_injective W).trans
    (LinearEquiv.ofEq _ _ hm)).finrank_eq.symm

end ExteriorRelative
end ClassicalFPP.SectionFour
