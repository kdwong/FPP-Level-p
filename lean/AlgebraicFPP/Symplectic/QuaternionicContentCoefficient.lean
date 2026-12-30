import AlgebraicFPP.Symplectic.QuaternionicCompactCharacter
import AlgebraicFPP.Symplectic.CompactLeviCoefficient
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer

/-! A two-sided coefficient on the actual inducing module selected at the content grading. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q
local notation "D" => realization α β hα hβ i₀
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "W" => Rows.compactWeight α β
open Langlands.HarishChandra
variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {lam : Dual ℂ (originalQuaternionicCompactCartan p q)}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) lam)

theorem coefficient :
    ∃ (v : Z.inducing.V) (r : Z.inducing.V →ₗ[ℂ] (Fin Z.lowestType.dim → ℂ)),
      r v ≠ 0 ∧
      (∀ i, ScalarOn Z.inducing.action v r ((j) ((a) i)) ((W) i)) ∧
      (∀ i k, i ≠ k → (c) i = (c) k → Rows.side i = Rows.side k →
        ∀ Y, (D).matrix Y = single i k 1 → ScalarOn Z.inducing.action v r Y 0) := by
  obtain ⟨v,r,hn,hd,ho⟩ := (C).compact_levi_coefficient Z.inducing Z.lowestType
    Z.lowestWeight Z.lowest.1 Z.lowest.2.1 (compactCharacter α β hα hβ i₀)
    (compactCharacter_lie α β hα hβ i₀)
    (compactCharacter_cartan α β hα hβ i₀ Z.lowestWeight Z.weight_shift)
  refine ⟨v,r,hn,?_,?_⟩
  · intro i
    exact Eq.mp (congrArg (ScalarOn Z.inducing.action v r ((j) ((a) i)))
      (lowest_eval α β hα hβ i₀ Z.lowestWeight Z.weight_shift i)) (hd ((a₀) i))
  · intro i k hik _ hs Y hY
    obtain ⟨hk,hf⟩ := compactCharacter_off α β hα hβ i₀ i k hik hs Y hY
    exact ho Y hk hf

end ClassicalFPP.SectionFive.Contents
