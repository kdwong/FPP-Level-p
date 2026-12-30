import ClassicalFPP.SymmetricHomogeneousPair
import ClassicalFPP.GKModuleMatrixAction

/-! Scalar degree and trace compensation for homogeneous symmetric coefficients. -/

noncomputable section
open ClassicalFPP.SectionFour

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)

/-- A scalar action on the defining coefficient acts with the prescribed
scalar degree on its homogeneous symmetric coefficient. -/
theorem symmetricHomogeneous_action_scalar (n : ℕ) (x : g) (c : ℂ)
    (hc : ∀ v : X.V, X.action x v = c • v) (a : (symmetricHomogeneous X n).V) :
    (symmetricHomogeneous X n).action x a = ((n : ℂ) * c) • a := by
  have hx : X.action x = c • (LinearMap.id : Module.End ℂ X.V) := LinearMap.ext hc
  have hE : SymmetricAlgebraDerivation.extension (X.action x) =
      c • SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ X.V) := by
    rw [hx]
    exact (SymmetricAlgebraDerivation.lieHom (V := X.V)).map_smul c LinearMap.id
  have ha := (mem_symmetricHomogeneousSubmodule X n a.val).mp a.property
  apply Subtype.ext
  change SymmetricAlgebraDerivation.extension (X.action x) a.val = _
  rw [hE, Derivation.smul_apply, ha, smul_smul, mul_comm c (n : ℂ)]
  rfl

theorem actionTrace_of_scalar [FiniteDimensional ℂ X.V] (x : g) (c : ℂ)
    (hc : ∀ v : X.V, X.action x v = c • v) :
    actionTrace X x = c * (Module.finrank ℂ X.V : ℂ) := by
  have hx : X.action x = c • (LinearMap.id : Module.End ℂ X.V) := LinearMap.ext hc
  change LinearMap.trace ℂ X.V (X.action x) = _
  rw [hx, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- On a two-dimensional defining coefficient, subtracting half the
algebraic degree from the trace parameter leaves the scalar exponent
$2t$, independently of the homogeneous degree. -/
theorem symmetricHomogeneous_twist_action_scalar [FiniteDimensional ℂ X.V]
    (h2 : Module.finrank ℂ X.V = 2) (n : ℕ) (χ : PairCharacter P) (x : g) (c t : ℂ)
    (hc : ∀ v : X.V, X.action x v = c • v)
    (hχ : χ.differential x = (t - (n : ℂ) / 2) * actionTrace X x)
    (a : (symmetricHomogeneous X n).V) :
    (pairCharacterTwist χ (symmetricHomogeneous X n)).action x a = (2 * t * c) • a := by
  rw [pairCharacterTwist_action, symmetricHomogeneous_action_scalar X n x c hc,
    hχ, actionTrace_of_scalar X x c hc, h2, Nat.cast_ofNat, ← add_smul]
  congr 1
  ring

end ClassicalFPP.Representations
