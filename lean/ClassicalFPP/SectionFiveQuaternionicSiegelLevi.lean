import ClassicalFPP.SectionFiveQuaternionicLevi
import ClassicalFPP.SectionFourSymplecticCompactGroup

/-! The full unitary Siegel Levi in the signature symplectic group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ClassicalFPP.SectionFour ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The centralizer of diag(1,-1) in the original signature matrix group. -/
def quaternionicSiegelLevi (ε : I → ℝ) : Subgroup (quaternionicSymplecticMatrixGroup ε) :=
  (unitsCentralizer (symplecticBlockGrading I)).comap
    (((Matrix.symplecticGroup I ℂ).subtype.toHomUnits).comp
      (quaternionicSymplecticMatrixGroup ε).subtype)

private theorem exists_LeviGroup_of_commute_grading (g : Matrix.symplecticGroup I ℂ)
    (h : Commute g.val (symplecticBlockGrading I)) :
    ∃ A : Matrix.GeneralLinearGroup I ℂ, symplecticLeviGroup A = g := by
  let k := (symplecticCayleyGroup (I := I)).symm g
  have hk : k ∈ symplecticComplexCompact := by
    rw [symplecticComplexCompact, Subgroup.mem_centralizer_singleton_iff]
    apply (symplecticCayleyGroup (I := I)).injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (symplecticCayleyGroup k).val *
      (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val =
        (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val * (symplecticCayleyGroup k).val
    rw [show symplecticCayleyGroup k = g from (symplecticCayleyGroup (I := I)).apply_symm_apply g,
      symplecticCayleyGroup_J, Matrix.mul_smul, Matrix.smul_mul, h.eq]
  let x : symplecticComplexCompact (I := I) := ⟨k, hk⟩
  refine ⟨symplecticCompactBlock x, (symplecticCompactConjugate_eq_Levi x).symm.trans ?_⟩
  exact (symplecticCayleyGroup (I := I)).apply_symm_apply g

def quaternionicSiegelLeviHom (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureGroup (Matrix.diagonal ε) →* quaternionicSiegelLevi ε where
  toFun g := ⟨quaternionicUnitaryLeviHom ε hε g, by
    change symplecticLeviGroupMatrix g.val * symplecticBlockGrading I =
      symplecticBlockGrading I * symplecticLeviGroupMatrix g.val
    simp [symplecticLeviGroupMatrix, symplecticBlockGrading, Matrix.fromBlocks_multiply]⟩
  map_one' := Subtype.ext (map_one (quaternionicUnitaryLeviHom ε hε))
  map_mul' g h := Subtype.ext (map_mul (quaternionicUnitaryLeviHom ε hε) g h)

theorem quaternionicSiegelLeviHom_bijective (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Bijective (quaternionicSiegelLeviHom ε hε) := by
  constructor
  · intro g h he
    exact quaternionicUnitaryLeviHom_injective ε hε (congrArg Subtype.val he)
  · intro g
    obtain ⟨A, hA⟩ := exists_LeviGroup_of_commute_grading g.val.val g.property
    have hu : A ∈ unitarySignatureGroup (Matrix.diagonal ε) :=
      (quaternionic_symplecticLevi_mem_iff ε hε A).mp (hA.symm ▸ g.val.property)
    exact ⟨⟨A, hu⟩, Subtype.ext (Subtype.ext hA)⟩

def quaternionicSiegelLeviEquiv (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureGroup (Matrix.diagonal ε) ≃* quaternionicSiegelLevi ε :=
  MulEquiv.ofBijective (quaternionicSiegelLeviHom ε hε) (quaternionicSiegelLeviHom_bijective ε hε)

@[simp] theorem quaternionicSiegelLeviEquiv_matrix (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (g : unitarySignatureGroup (Matrix.diagonal ε)) :
    (quaternionicSiegelLeviEquiv ε hε g).val.val.val = symplecticLeviGroupMatrix g.val := rfl

end ClassicalFPP.SectionFive
