import ClassicalFPP.EnvelopingCoaction
import AlgebraicFPP.Symplectic.FlowCenter
import SharedGK.Modules.Basic

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
local notation "uMap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

/-- Triviality of the induced action on the centre is independent of the
chosen Lie algebra coordinates. -/
theorem FixesCenter.of_conjugate (L : g ≃ₗ⁅ℂ⁆ l) (f : g ≃ₗ⁅ℂ⁆ g)
    (h : FixesCenter ((L.symm.trans f).trans L)) : FixesCenter f := by
  intro z
  have he : uMap ((L.symm.trans f).trans L) (uMap L z.val) = uMap L z.val :=
    congrArg Subtype.val (h (envelopingCenterMapOfLieEquiv L z))
  rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, AlgEquiv.trans_apply,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, AlgEquiv.trans_apply,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm, AlgEquiv.symm_apply_apply] at he
  exact Subtype.ext ((uMap L).injective he)

variable {K : Type} [Group K] (P : HarishChandraPair K g)

/-- An element of the algebraic compact group acts on the Lie algebra
by a Lie algebra automorphism. -/
def pointAdjoint (k : K) : g ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective
    (⟨P.adjoint k,P.map_lie k _ _⟩ : g →ₗ⁅ℂ⁆ g)
    (Representation.apply_bijective P.adjoint k)

theorem adjointU_eq (k : K) : adjointU P k = (uMap (pointAdjoint P k)).toAlgHom := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro X
  change adjointU P k (UniversalEnvelopingAlgebra.ι ℂ X) = uMap (pointAdjoint P k) (UniversalEnvelopingAlgebra.ι ℂ X)
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
    adjointU, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem central_covariance (X : GK.{0} P) (k : K) (h : FixesCenter (pointAdjoint P k))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) (v : X.V) :
    X.compactAction k (UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val v) =
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val (X.compactAction k v) := by
  have hz : adjointU P k z.val = z.val := by
    rw [adjointU_eq]
    exact congrArg Subtype.val (h z)
  rw [enveloping_covariance X.isGK, hz]

end ClassicalFPP.InnerConjugacy
