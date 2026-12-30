import AlgebraicFPP.InnerCentralCovariance
import ClassicalFPP.SectionFourMatrixPermutationCenter

noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Inner automorphisms of a matrix Lie algebra with an arbitrary
finite index set act trivially on the centre of its enveloping algebra. -/
theorem matrix_inner_fixesCenter (f : M ≃ₗ⁅ℂ⁆ M) (g : Mˣ)
    (hf : ∀ Y, f Y = g.val * Y * (g⁻¹).val) : FixesCenter f := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  let a := (E.toLieEquiv.symm.trans f).trans E.toLieEquiv
  apply FixesCenter.of_conjugate E.toLieEquiv
  have ha (X : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) :
      a X = (Units.map E.toMonoidHom g).val * X * ((Units.map E.toMonoidHom g)⁻¹).val := by
    change E (f (E.symm X)) = E g.val * X * E (g⁻¹).val
    rw [hf,map_mul,map_mul,E.apply_symm_apply]
  intro z
  apply Subtype.ext
  change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ a).toAlgHom z.val = z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
  exact SectionFour.matrixInner_envelopingCenter_fixed _ (Units.map E.toMonoidHom g)
    a.toLieHom ha z

end ClassicalFPP.InnerConjugacy
