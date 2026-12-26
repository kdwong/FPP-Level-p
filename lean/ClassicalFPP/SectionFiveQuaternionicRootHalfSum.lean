import ClassicalFPP.CartanRootHalfSumTransport
import ClassicalFPP.SectionFiveQuaternionicFullRootCoordinates
import ClassicalFPP.SymplecticCartanHalfSum

/-! The positive-root half-sum of the original quaternionic full Cartan. -/

noncomputable section

set_option maxHeartbeats 300000
set_option autoImplicit false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => quaternionicFullCartan ε hε
local notation "h" => minusculeCartan (I := Idx)
local notation "F" => quaternionicFullWeightToMinuscule p q
local notation "f" => quaternionicFullCartanEquiv ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The exact bijection from the original full roots to the standard symplectic roots. -/
def quaternionicFullRootEquiv : (H).root ≃ (h).root :=
  (exists_rootEquiv_of_weightEquiv H h F
    (quaternionicFullRoot_to_minuscule p q) (minusculeRoot_to_quaternionic p q)).choose

theorem quaternionicFullRootEquiv_linear (α : (H).root) :
    (quaternionicFullRootEquiv p q α).val.toLinear = F α.val.toLinear :=
  (exists_rootEquiv_of_weightEquiv H h F
    (quaternionicFullRoot_to_minuscule p q) (minusculeRoot_to_quaternionic p q)).choose_spec α

attribute [local irreducible] quaternionicFullRootEquiv quaternionicFullWeightToMinuscule

theorem quaternionicFullRootEquiv_apply (α : (H).root) (T : H) :
    (quaternionicFullRootEquiv p q α).val (f T) = α.val T := by
  have hα := LinearMap.congr_fun (quaternionicFullRootEquiv_linear p q α) (f T)
  simpa only [quaternionicFullWeightToMinuscule_apply, LieEquiv.symm_apply_apply,
    Weight.toLinear_apply] using hα

/-- Transport preserves the half-sum of the roots positive at every chosen Cartan element. -/
theorem quaternionicFullRootHalfSum_transport (T : H) :
    F (cartanRootHalfSum H (fun α ↦ 0 < (α.val T).re)) =
      cartanRootHalfSum h (fun β ↦ 0 < (β.val (f T)).re) := by
  have hp : (fun α : (H).root ↦ 0 < (α.val T).re) =
      (fun α : (H).root ↦ 0 < ((quaternionicFullRootEquiv p q α).val (f T)).re) := by
    funext α
    rw [quaternionicFullRootEquiv_apply]
  have he := congrArg (fun P : (H).root → Prop ↦ F (cartanRootHalfSum H P)) hp
  have hs := cartanRootHalfSum_weightEquiv H h F (quaternionicFullRootEquiv p q)
    (quaternionicFullRootEquiv_linear p q) (fun β ↦ 0 < (β.val (f T)).re)
  exact he.trans hs

theorem originalQuaternionicFullWeightBasis_parameter (a : Idx → ℝ) (i : Idx) :
    originalQuaternionicFullWeightBasis p q i (quaternionicFullCartanParameter ε hε a) =
      (a i : ℂ) := by
  rw [originalQuaternionicFullWeightBasis_eval, quaternionicFullCartanEquiv_parameter,
    symplecticDiagonalParameter_coordinates]

/-- In every ordered positive coordinate chamber the original quaternionic
full half-sum has coordinates `(N,N-1,...,1)`. -/
theorem quaternionicFullRootHalfSum_ordered (a : Idx → ℝ)
    (e : Fin (p + q) ≃ Idx) (horder : StrictAnti (a ∘ e)) (hpos : ∀ i, 0 < a i) :
    cartanRootHalfSum H
        (fun α ↦ 0 < (α.val (quaternionicFullCartanParameter ε hε a)).re) =
      ∑ i : Fin (p + q), (((p + q : ℕ) : ℂ) - i.val) •
        originalQuaternionicFullWeightBasis p q (e i) := by
  apply symplectic_cartanRootHalfSum_ordered H (originalQuaternionicFullWeightBasis p q)
    (originalQuaternionicFull_rootSystem_range p q) e
    (quaternionicFullCartanParameter ε hε a)
  · intro i j hij
    simpa only [originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re,
      Function.comp_apply] using horder hij
  · intro i
    simpa only [originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re] using hpos i

end ClassicalFPP.SectionFive
