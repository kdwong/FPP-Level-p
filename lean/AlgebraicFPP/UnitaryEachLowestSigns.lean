import AlgebraicFPP.UnitaryEachLowestWitness
import AlgebraicFPP.SimpleCompactNormalization
import ClassicalFPP.SectionFourReductiveHermitianFactors

/-! Opposite signs for the given Hermitian form at every lowest compact type. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- No sign convention is needed for (U1). On the original nonzero
Hermitian form one vector in an adjacent isotypic subspace has sign
opposite to every nonzero vector in the specified lowest isotypic subspace. -/
theorem PacketMember.opposite_signs_at_each_lowest (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) (hc : d.IsFundamental)
    {ℓ h : ℝ} (hg : d.HasGap ℓ h) (pts : SectionFive.CompactRealization F.conjugation)
    (G : X.InvariantHermitianForm F.conjugation) (hG : G.toForm ≠ 0)
    (μ : UnitaryWeight p q) (hl : F.IsLowestOnModule X μ) :
    ∃ (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
      (hτ : (μ.shift ε i j).IsDominantIntegral),
      F.IsDirectionalNeighbor μ (μ.shift ε i j) ε ∧
      ∃ w ∈ (F.compactType (μ.shift ε i j) hτ).isotypic X.coaction,
        ∀ u ∈ (F.compactType μ hl.1).isotypic X.coaction, u ≠ 0 →
          (G.toForm u u).re * (G.toForm w w).re < 0 := by
  have hn : G.toForm.Nondegenerate := by
    obtain ⟨k,hs,_,hr⟩ := pts
    exact InvariantHermitianForm.pair_nondegenerate_of_irreducible k hs hr G hX.1 hG
  obtain ⟨H,hH,he,hpos⟩ := G.normalize_on_simple_type pts hX.1 hn
    (F.compactType μ hl.1) hl.2.1 (hX.lowest_once std hd μ hl.1 hl)
  obtain ⟨ε,i,j,⟨hτ,w,hw,hw'⟩,ha⟩ := hX.witness_for_each_lowest std hd hc hg H hH μ hl
    ⟨hl.1,hl.2.1,hpos⟩
  refine ⟨ε,i,j,hτ,ha,w,hw,?_⟩
  intro u hu hu'
  have hs := mul_neg_of_pos_of_neg (hpos u hu hu') hw'
  rcases he with he|he
  · rwa [he] at hs
  · rw [he] at hs
    change (-(G.toForm u u).re) * (-(G.toForm w w).re) < 0 at hs
    rwa [neg_mul_neg] at hs

end UnitaryMatrixCoordinates

end ClassicalFPP
