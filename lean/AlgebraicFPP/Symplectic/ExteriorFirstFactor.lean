import AlgebraicFPP.Symplectic.ExteriorProjection
import AlgebraicFPP.Symplectic.ExteriorInduction
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.LeviInfinitesimalParameter

/-! Relative induction for a product parabolic with connected first Levi. -/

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

/-- Select the two irreducible inducing factors and identify the entire
induction, restricted to the first Lie algebra, as the induced module
tensored with the underlying vector space of the second factor. -/
theorem first_factor (hconn : ∀ x : ℂ ⊗[ℝ] I, x * x = x → x = 0 ∨ x = 1)
    (hx : EnvelopingCoaction.PreservesBracket X.adjoint)
    (V : Representations.{0} L) (hV : V.IsHarishChandra) (hi : V.IsIrreducible) :
    ∃ Z : Representations.{0} Q.leviPair, Z.IsHarishChandra ∧ Z.IsIrreducible ∧
      (∃ a : V.V →ₗ[ℂ] Z.V, a ≠ 0 ∧
        ∀ x v, a (V.action (d.levi (x,0)) v) = Z.action x (a v)) ∧
      let U := (N.rightInductionFunctor hx N.degree).obj V
      let U₁ := Q.rightCohomologicalInduction Q.degree Z
      ∃ (Y : Representations.{0} S), Y.IsHarishChandra ∧ Y.IsIrreducible ∧
        ∃ e : U.V ≃ₗ[ℂ] (U₁.V ⊗[ℂ] Y.V),
          ∀ x v, e (U.action (d.lie (x,0)) v) = (U₁.action x).rTensor Y.V (e v) := by
  have hJ : AlgebraicPointsSeparate (J) := (inferInstance : (Tl).Presentation).separates
  have hK : AlgebraicPointsSeparate (K) := (inferInstance : (R).Presentation).separates
  let V₀ := d.on_levi.pull hJ V
  have hv : V₀.IsHarishChandra := d.on_levi.harishChandra hJ hV
  obtain ⟨Z,Y,hZ,iZ,hY,iY,f,hf⟩ := AlgebraicProduct.decomposition Q.leviPair S V₀
    hJ (d.on_levi.irreducible hJ hi) (V₀.admissible hv)
  have hp := AlgebraicProduct.first_projection hJ Z Y f.toLinearMap hf iZ iY f.surjective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] I)) :=
    Module.Finite.of_injective Q.ambientPair.inclusion.toLinearMap
      (inferInstance : Q.ambientPair.Presentation).injective
  obtain ⟨ψ,hψ⟩ := Z.exists_centralCharacter_of_connected
    (inferInstance : Q.leviPair.Presentation).separates hconn iZ
  obtain ⟨ξ,hξ⟩ := Q.exists_leviInfinitesimalParameter Z ψ hψ
  obtain ⟨e⟩ := d.middle_induction_iso hJ Z Y V f hf ξ hξ hK hx (Y.admissible hY)
  refine ⟨Z,hZ,iZ,hp,Y,hY,iY,LinearEquiv.ofBijective (linearMap e.hom)
    ⟨injective_of_mono _,surjective_of_epi _⟩,?_⟩
  exact AlgebraicProduct.first_action hK (Q.rightCohomologicalInduction Q.degree Z)
    Y (linearMap e.hom) (morphism_intertwines e.hom)

end ExteriorRelative
end ClassicalFPP.SectionFour
