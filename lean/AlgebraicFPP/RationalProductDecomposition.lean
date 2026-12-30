import AlgebraicFPP.RationalProductFactors
import SharedGK.HermitianForms.Hermitian

/-! Rational tensor factors for the two specified compact groups. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour.AlgebraicProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [S : Q.Presentation]
  (X : Representations.{0} (productPairCoordinates P Q))
local notation "C₀" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)

theorem rational_factors
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{0} P) (W : Representations.{0} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      letI := productRationalTensor U.coaction W.coaction
      letI := X.coaction
      ∃ F : Hom ℂ (C₀) (U.V ⊗[ℂ] W.V) X.V, Function.Bijective F ∧
        ∀ x y v w, F (U.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
          X.action (x,y) (F (v ⊗ₜ[ℂ] w)) := by
  have ha : SeparatingPointFamily fun k ↦ (R.pointsEquiv.toMonoidHom k).ofConv := by
    intro x y he
    apply R.separates x y
    intro a
    obtain ⟨k,rfl⟩ := R.point_surjective a
    exact he k
  have hb : SeparatingPointFamily fun k ↦ (S.pointsEquiv.toMonoidHom k).ofConv := by
    intro x y he
    apply S.separates x y
    intro a
    obtain ⟨k,rfl⟩ := S.point_surjective a
    exact he k
  exact rational_factors_of_maps P Q X (G := R.K) (H := S.K)
    R.pointsEquiv.toMonoidHom S.pointsEquiv.toMonoidHom ha hb hX hadm

end ClassicalFPP.SectionFour.AlgebraicProduct
