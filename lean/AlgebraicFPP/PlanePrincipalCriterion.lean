import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneJointLieAction
import AlgebraicFPP.PlaneNormalizedEvaluation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

open WithConv ClassicalFPP.RationalComodule
variable {n : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

open OrdinaryInduction SectionFour.RealPlane
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "ev₀" => N.parameterEvaluation hP χ Z

/-- The scalar by which the parabolic acts after restriction to the
identity is the sum of the inducing weight and the half-density shift. -/
theorem eigenvalue_at_identity (a : N.parabolicData.parabolic)
    (ha : Z.action (N.parabolicData.projection a) = 0)
    {r : ℂ} (hr : N.halfDensity.differential a + χ.differential a = r)
    (v : ((N.parameterFunctor χ hP).obj Z).V) : ev₀ (((N.parameterFunctor χ hP).obj Z).action a.val v) = r • ev₀ v := by
  rw [N.parameterEvaluation_action,ha,hr,LinearMap.zero_apply,zero_add]

/-- In an ordinary series the normalized diagonal weight one and
the trivial upper unipotent action suffice at each pair of opposite
parities with equal exponent. -/
theorem limit_of_principal (hχ : (χ.value : B) = 1)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (j : Fin n → planeLie →ₗ⁅ℂ⁆ g)
    (ht : MeetsPlaneComponents N (fun i ↦ j i planeH))
    (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ ((N.parameterFunctor χ hP).obj Z).V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (he : ∀ u i, ((N.parameterFunctor χ hP).obj Z).action (j i planeH) (e u) = frequency d u i • e u)
    (i : Fin n) (a b : N.parabolicData.parabolic)
    (ha : a.val = j i (planeE + planeF)) (hb : b.val = j i (planeE - planeF - planeH))
    (hwa : Z.action (N.parabolicData.projection a) = 0)
    (hwb : Z.action (N.parabolicData.projection b) = 0)
    (hra : N.halfDensity.differential a + χ.differential a = 1)
    (hrb : N.halfDensity.differential b + χ.differential b = 0) :
    LimitEvaluation ((N.parameterFunctor χ hP).obj Z).lieAction j e i := by
  refine ⟨Z.V, inferInstance, inferInstance, ev₀,
    parameter_nonzero N hP χ Z hχ hspan _ ht e hd he, ?_, ?_⟩
  · intro v
    rw [← ha]
    exact (eigenvalue_at_identity N hP χ Z a hwa hra v).trans (one_smul ℂ _)
  · intro v
    rw [← hb]
    exact (eigenvalue_at_identity N hP χ Z b hwb hrb v).trans (zero_smul ℂ _)

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
