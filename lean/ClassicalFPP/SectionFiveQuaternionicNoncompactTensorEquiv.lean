import ClassicalFPP.SectionFiveQuaternionicOriginalNoncompact
import ClassicalFPP.SectionFiveQuaternionicProductPointBlocks
import ClassicalFPP.SectionFourSymplecticCartan

/-! Linear identification of the original noncompact Cartan summand with
the tensor product of the two defining symplectic spaces. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

/-- The original negative Cartan eigenspace is exactly the tensor product
of the two defining symplectic spaces. -/
def originalQuaternionicNoncompactTensorEquiv :
    ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) ≃ₗ[ℂ]
      (originalQuaternionicSymplecticCartanPair p q).p := by
  let e := quaternionicSymplecticComplexification ε hε
  let P := originalQuaternionicSymplecticCartanPair p q
  let T := quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)
  let F : ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) →ₗ[ℂ] P.p := {
    toFun t := ⟨e.symm (T t).val, by
      apply (cartan_noncompact_iff_theta_neg P _).mpr
      apply (originalQuaternionic_noncompact_mem_iff p q _).mp
      change e (e.symm (T t).val) ∈ quaternionicNoncompactSpace
      rw [e.apply_symm_apply]
      exact (T t).property⟩
    map_add' u v := by
      apply Subtype.ext
      simp only [map_add, Submodule.coe_add]
    map_smul' c u := by
      apply Subtype.ext
      simp only [map_smul, Submodule.coe_smul, RingHom.id_apply] }
  apply LinearEquiv.ofBijective F
  constructor
  · intro u v huv
    apply T.injective
    apply Subtype.ext
    apply e.symm.injective
    exact congrArg Subtype.val huv
  · intro x
    have hx : complexificationLieEquiv P.theta x.val = -x.val :=
      (cartan_noncompact_iff_theta_neg P _).mp x.property
    let y : quaternionicNoncompactSpace (I := Fin p) (J := Fin q) :=
      ⟨e x.val, (originalQuaternionic_noncompact_mem_iff p q x.val).mpr hx⟩
    refine ⟨T.symm y, ?_⟩
    apply Subtype.ext
    change e.symm (T (T.symm y)).val = x.val
    rw [T.apply_symm_apply]
    exact e.symm_apply_apply x.val

end ClassicalFPP.SectionFive
