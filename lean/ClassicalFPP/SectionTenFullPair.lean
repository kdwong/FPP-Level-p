import SharedGK.Modules.Subpairs
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.LieRangePair

/-! The whole second pair regarded as a parabolic. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ClassicalFPP.SectionTen
open RationalComodule

variable {A h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing h] [LieAlgebra ℂ h] (Q : GKCoordinates A h) [Q.Presentation]
local notation "T" => (⊤ : LieSubalgebra ℂ h)

theorem top_surjective : Function.Surjective (T).incl :=
  fun x ↦ ⟨⟨x,trivial⟩,rfl⟩

def topEquiv : (T) ≃ₗ⁅ℂ⁆ h :=
  LieEquiv.ofBijective (T).incl ⟨Subtype.val_injective,top_surjective⟩

/-- The pair obtained by taking the entire Lie algebra as a subalgebra. -/
def wholePair : GKCoordinates A (T) where
  inclusion := topEquiv.symm.toLieHom.comp Q.inclusion
  adjoint := transport Q.adjoint topEquiv.toLinearEquiv

theorem whole_inclusion : (T).incl.comp (wholePair Q).inclusion = Q.inclusion :=
  LieHom.ext fun x ↦ topEquiv.apply_symm_apply (Q.inclusion x)

theorem whole_adjoint :
    (T).incl.toLinearMap.rTensor A ∘ₗ (wholePair Q).adjoint.coact =
      Q.adjoint.coact ∘ₗ (T).incl.toLinearMap := by
  let _ := (wholePair Q).adjoint
  let _ := Q.adjoint
  exact (transportHom Q.adjoint topEquiv.toLinearEquiv).map_coact

instance wholePairPresentation : (wholePair Q).Presentation :=
  (inferInstance : Q.Presentation).subalgebra (wholePair Q) (whole_inclusion Q) (whole_adjoint Q)

/-- An action of the second pair regarded as an action of the full subalgebra. -/
@[instance_reducible] def wholeModule (Y : Representations.{0} Q) : Representations.{0} (wholePair Q) :=
  (Representations.restrictLieFunctor (T).incl (whole_inclusion Q) (whole_adjoint Q)).obj Y

theorem wholeModule_coaction (Y : Representations.{0} Q) :
    (wholeModule Q Y).coaction = Y.coaction :=
  Representations.inflate_coaction (T).incl (whole_inclusion Q) (whole_adjoint Q) Y

end ClassicalFPP.SectionTen
