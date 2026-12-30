import AlgebraicFPP.Symplectic.RadicalWeightEvaluation
import AlgebraicFPP.Symplectic.DualRootTrace
import AlgebraicFPP.Symplectic.QuaternionicLeviMatrices
import ClassicalFPP.SectionFiveQuaternionicRootHalfSum

/-! The full radical half-sum, including repeated contents. -/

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
open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

include hα hβ in
theorem full_sum (i : I) :
    (∑ γ : (H).root, if 0 < (γ.val (quaternionicFullCartanParameter ε hε (c))).re
      then γ.val ((a) i) else 0) = traceEntry (c) i := by
  exact dual_trace (b) ((a) i) (quaternionicFullCartanParameter ε hε (c))
    i (fun k ↦ coordinate_eval k i) (c) (quaternionicContentCoordinates_pos hα hβ)
    (originalQuaternionicFullWeightBasis_parameter p q (c))
    (IsKilling.rootSystem (H)).root (originalQuaternionicFull_rootSystem_range p q)

theorem full_trace (i : I) :
    2 * (Q).rhoU ((a) i) = traceEntry (c) i := by
  exact ((Q).twice_rhoU_apply ((a) i)).trans (full_sum α β hα hβ i)

theorem rho_repr (i : I) :
    (b).repr (Q).rhoU i = traceEntry (c) i / 2 := by
  rw [coordinate_repr]
  exact eq_div_of_mul_eq (by norm_num : (2 : ℂ) ≠ 0)
    ((mul_comm _ _).trans (full_trace α β hα hβ i₀ i))

end ClassicalFPP.SectionFive.Contents
