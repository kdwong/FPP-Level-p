import ClassicalFPP.SpinResidualVolumeLabels

noncomputable section

open Module Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

theorem coordinateSubsetVolume_involute (s : Finset I) :
    CliffordAlgebra.involute (coordinateSubsetVolume s) = (-1 : ℂ) ^ s.card • coordinateSubsetVolume s := by
  simp only [coordinateSubsetVolume, map_smul]
  rw [complexCliffordOrderedBasis_involute (form I) (Pi.basisFun ℂ I) form_ortho]
  exact smul_comm ..

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- Precomposition by the Clifford grade involution changes the full extension but preserves the Spin action. -/
def gradeTwistedAction : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X :=
  F.comp CliffordAlgebra.involute

theorem gradeTwistedAction_even (a : CliffordAlgebra.even (form I)) :
    gradeTwistedAction F a.val = F a.val := by
  simp only [gradeTwistedAction, AlgHom.comp_apply, CliffordAlgebra.involute_eq_of_mem_even a.property]

theorem gradeTwistedAction_representation : fullRepresentation (gradeTwistedAction F) = fullRepresentation F := by
  apply DFunLike.ext
  intro g
  apply LinearMap.ext
  intro v
  exact congrArg (fun T : Module.End ℂ X ↦ T v)
    (gradeTwistedAction_even F (realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)) g))

theorem coordinate_gradeTwistedAction (i : I) : coordinate (gradeTwistedAction F) i = -coordinate F i := by
  change F (CliffordAlgebra.involute (CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i))) =
    -F (CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I i))
  rw [CliffordAlgebra.involute_ι, map_neg]

theorem axisInvolution_gradeTwistedAction (i₀ : I) :
    axisInvolution (gradeTwistedAction F) i₀ = -axisInvolution F i₀ := by
  simp only [axisInvolution, coordinate_gradeTwistedAction, smul_neg]

theorem volume_gradeTwistedAction :
    volume (gradeTwistedAction F) = (-1 : ℂ) ^ Fintype.card I • volume F := by
  simpa only [coordinateSubsetVolume_univ, map_smul, Finset.card_univ,
    volume, gradeTwistedAction, AlgHom.comp_apply] using
    congrArg F (coordinateSubsetVolume_involute (Finset.univ : Finset I))

theorem residualVolume_gradeTwistedAction (ho : Odd (Fintype.card I)) (i₀ : I) :
    residualVolume (gradeTwistedAction F) i₀ = residualVolume F i₀ := by
  have he : Even (({i₀} : Finset I)ᶜ).card := by
    obtain ⟨r, hr⟩ := ho
    refine ⟨r, ?_⟩
    have hc : (({i₀} : Finset I)ᶜ).card = Fintype.card I - 1 := by simp [Finset.card_compl]
    omega
  simpa only [residualVolume, gradeTwistedAction, AlgHom.comp_apply, map_smul,
    he.neg_one_pow, one_smul] using
    congrArg F (coordinateSubsetVolume_involute ({i₀} : Finset I)ᶜ)

variable (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))

include hF in
theorem gradeTwistedAction_even_surjective :
    Function.Surjective ((gradeTwistedAction F).comp (CliffordAlgebra.even (form I)).val) := by
  intro T
  obtain ⟨a, ha⟩ := hF T
  exact ⟨a, (gradeTwistedAction_even F a).trans ha⟩

variable [Nontrivial X]

/-- In odd dimension the ambient sign reverses under a change of full Clifford extension. -/
theorem ambientVolumeSign_gradeTwistedAction (ho : Odd (Fintype.card I)) :
    ambientVolumeSign (gradeTwistedAction F) (gradeTwistedAction_even_surjective F hF) =
      -ambientVolumeSign F hF := by
  symm
  apply ambientVolumeSign_unique
  rw [volume_gradeTwistedAction, ho.neg_one_pow, neg_one_smul,
    volume_eq_ambientVolumeSign F hF, neg_smul]

theorem residualVolumeScalar_gradeTwistedAction (ho : Odd (Fintype.card I)) (i₀ : I) :
    residualVolumeScalar (gradeTwistedAction F) (gradeTwistedAction_even_surjective F hF) i₀ =
      -residualVolumeScalar F hF i₀ := by
  simp only [residualVolumeScalar, ambientVolumeSign_gradeTwistedAction F hF ho, mul_neg]

end ClassicalFPP.SpinClifford
