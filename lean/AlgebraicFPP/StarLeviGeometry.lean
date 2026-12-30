import AlgebraicFPP.StarInterval
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionEightRetainedEmbedding
import ClassicalFPP.SectionSevenLeviCover

/-! The product covering of a residual Levi subgroup. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

open SectionFour

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation]

/-- The residual summand is the first factor of a product covering the Levi pair.
The compact groups are connected and their product may have a finite central
kernel. The only prescribed Lie algebra map is extension by zero on the
retained isotropic coordinates. -/
def HasResidualCover (C : StarCoordinates D n) (L : Longest (S) d t)
    (U : BottomLayerCartan D Q) : Prop :=
  ∃ (A₁ g₁ : Type) (_ : CommRing A₁) (_ : HopfAlgebra ℝ A₁)
    (_ : LieRing g₁) (_ : LieAlgebra ℝ g₁)
    (_ : FiniteDimensional ℝ g₁) (_ : IsSemisimple ℝ g₁)
    (_ : IsKilling ℂ (ℂ ⊗[ℝ] g₁)) (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₁))
    (P₁ : CartanPair A₁ g₁) (_ : P₁.pairCoordinates.Presentation)
    (D₁ : CompactWeightData P₁) (C₁ : StarCoordinates D₁ d)
    (_ : CompactRealization A₁) (hP₁ : P₁.AdjointDefinedOverReal)
    (A₂ g₂ : Type) (_ : CommRing A₂) (_ : HopfAlgebra ℝ A₂)
    (_ : LieRing g₂) (_ : LieAlgebra ℂ g₂)
    (P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂) (_ : P₂.Presentation)
    (γ₂ : PairConjugation P₂) (_ : SectionFive.CompactRealization γ₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (g := (ℂ ⊗[ℝ] g₁) × g₂)
      (productPairCoordinates P₁.pairCoordinates P₂))
    (F : SectionSeven.PairCover (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (h := (ℂ ⊗[ℝ] g₁) × g₂)
      (Q := productPairCoordinates P₁.pairCoordinates P₂) (Q.leviPairConjugation U.realAdjoint) γ),
    ProductConjugationCompatibility (Q₁ := P₁.pairCoordinates) (Q₂ := P₂) (P₁.pairCoordinatesConjugation hP₁) γ₂ γ ∧
    D₁.HasKillingNorm ∧
    (∀ a : ℂ ⊗[ℝ] A₁, a * a = a → a = 0 ∨ a = 1) ∧
    (∀ a : ℂ ⊗[ℝ] A₂, a * a = a → a = 0 ∨ a = 1) ∧
    Function.Injective P₂.inclusion ∧ L.toRetains.OnRetainedBlock C C₁ F.lie

end ClassicalFPP.ABPTV
