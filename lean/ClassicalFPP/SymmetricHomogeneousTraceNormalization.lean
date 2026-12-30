import ClassicalFPP.SymmetricHomogeneousScalar

/-! Trace compensation for the full homogeneous symmetric action. -/

noncomputable section
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (U : Representations.{u} P)

/-- In dimension two, subtracting half the trace gives a traceless operator. -/
theorem actionTrace_sub_half [FiniteDimensional ℂ U.V]
    (h2 : Module.finrank ℂ U.V = 2) (X : g) :
    LinearMap.trace ℂ U.V
      (U.action X - (actionTrace U X / 2) • (LinearMap.id : Module.End ℂ U.V)) = 0 := by
  rw [map_sub, map_smul, LinearMap.trace_id, h2]
  change actionTrace U X - (actionTrace U X / 2) * (2 : ℂ) = 0
  ring

/-- A twist by $(t-n/2)c$ replaces the scalar part $c/2$ of the defining
action by $tc$ on its degree-$n$ symmetric coefficient. -/
theorem symmetricHomogeneous_twist_action_trace_compensation
    (n : ℕ) (χ : PairCharacter P) (X : g) (c t : ℂ)
    (hχ : χ.differential X = (t - (n : ℂ) / 2) * c)
    (v : (symmetricHomogeneous U n).V) :
    let a : SymmetricAlgebra ℂ U.V := v.val
    ((pairCharacterTwist χ (symmetricHomogeneous U n)).action X v).val =
      SymmetricAlgebraDerivation.extension
        (U.action X - (c / 2) • (LinearMap.id : Module.End ℂ U.V)) a +
          (t * c) • a := by
  intro a
  have hv : SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ U.V) a =
      (n : ℂ) • a := (mem_symmetricHomogeneousSubmodule U n v.val).mp v.property
  have hD : SymmetricAlgebraDerivation.extension
      (U.action X - (c / 2) • (LinearMap.id : Module.End ℂ U.V)) =
      SymmetricAlgebraDerivation.extension (U.action X) -
        (c / 2) • SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ U.V) := by
    change (SymmetricAlgebraDerivation.lieHom (V := U.V))
      (U.action X - (c / 2) • LinearMap.id) = _
    rw [map_sub, map_smul]
    rfl
  rw [pairCharacterTwist_action]
  change SymmetricAlgebraDerivation.extension (U.action X) a +
    (χ.differential X) • a = _
  rw [hD, Derivation.sub_apply, Derivation.smul_apply, hv, hχ, smul_smul]
  have he : (t - (n : ℂ) / 2) * c = -(c / 2 * (n : ℂ)) + t * c := by ring
  rw [he, add_smul, neg_smul, ← add_assoc, sub_eq_add_neg]

end ClassicalFPP.Representations
