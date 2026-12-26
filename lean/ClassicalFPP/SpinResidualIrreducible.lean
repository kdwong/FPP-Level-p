import ClassicalFPP.SpinResidualWords
import Mathlib.RepresentationTheory.Irreducible

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The residual spin operators span all endomorphisms of either half-spin space. -/
theorem residual_half_span (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) (hε : ε * ε = 1) (i₀ : I) :
    Submodule.span ℂ (Set.range ((halfRepresentation F ε).comp (residualInclusion i₀))) = ⊤ := by
  classical
  let A := evenCliffordVolumeAction (form I) (Pi.basisFun ℂ I) form_ortho F ε
  let B := complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho
  let R : Representation ℂ (spinGroup (residualForm i₀)) (chirality F.toAlgHom ε) :=
    (halfRepresentation F ε).comp (residualInclusion i₀)
  let T := Submodule.span ℂ (Set.range R)
  have hε₀ : ε ≠ 0 := by intro h; simp [h] at hε
  have hno (s : {s : Finset I // Even s.card}) (hi : i₀ ∉ s.val) : A (B s) ∈ T := by
    obtain ⟨g, hg⟩ := exists_residual_basisWord i₀ s hi
    apply Submodule.subset_span
    exact ⟨g, congrArg A hg⟩
  have hmem (s : {s : Finset I // Even s.card}) : A (B s) ∈ T := by
    by_cases hi : i₀ ∈ s.val
    · have hec : Even s.valᶜ.card := by
        rw [Finset.card_compl]
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := s.property
        have hs := Finset.card_le_univ s.val
        exact ⟨a - b, by omega⟩
      let sc : {s : Finset I // Even s.card} := ⟨s.valᶜ, hec⟩
      let k := Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
        (-1 : ℂ) ^ cliffordMonomialSquareExponent s.val.card
      let sign := exteriorComplementSign (Pi.basisFun ℂ I) s.val
      have hm := hno sc (by simpa only [sc, Finset.mem_compl, not_not] using hi)
      have hrel : ε • A (B s) = k • (sign • A (B sc)) := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have hx : F (normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I)) x.val =
            ε • x.val := Module.End.mem_eigenspace_iff.mp x.property
        have h := congrArg (fun z : CliffordAlgebra (form I) ↦ F z x.val)
          (cliffordBasis_mul_normalizedVolume (form I) (Pi.basisFun ℂ I) form_ortho form_coordinate s.val)
        simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, hx] at h
        change ε • F (B s).val x.val = k • (sign • F (B sc).val x.val)
        simpa only [B, complexCliffordOrderedEvenBasis_val] using h
      have hs : ε • A (B s) ∈ T := by
        rw [hrel]
        exact T.smul_mem k (T.smul_mem sign hm)
      simpa only [smul_smul, inv_mul_cancel₀ hε₀, one_smul] using T.smul_mem ε⁻¹ hs
    · exact hno s hi
  have hΩ := normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I)
    form_ortho form_coordinate
  have hA : Function.Surjective A :=
    evenCliffordVolumeAction_surjective (form I) (Pi.basisFun ℂ I) form_ortho F he hΩ ε hε
  have hrange : Set.range (fun s ↦ A (B s)) = A.toLinearMap '' Set.range B := by
    rw [← Set.range_comp]
    rfl
  have hspan : Submodule.span ℂ (Set.range (fun s ↦ A (B s))) = ⊤ := by
    rw [hrange, ← Submodule.map_span A.toLinearMap, B.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hA
  change T = ⊤
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  exact hmem s

/-- Each half-spin representation remains irreducible on the actual perpendicular spin subgroup. -/
theorem residual_half_irreducible (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) (hε : ε * ε = 1) (i₀ : I) :
    Representation.IsIrreducible ((halfRepresentation F ε).comp (residualInclusion i₀)) := by
  let : Nonempty I := ⟨i₀⟩
  let : Nontrivial (chirality F.toAlgHom ε) :=
    nontrivial_evenCliffordVolumeEigenspace (form I) (Pi.basisFun ℂ I) form_ortho F he
      (normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I) form_ortho form_coordinate) ε hε
  exact irreducible_of_span_endomorphisms_eq_top _ (residual_half_span F he ε hε i₀)

/-- Schur's lemma gives multiplicity one for either irreducible residual half-spin space. -/
theorem residual_half_end_finrank [FiniteDimensional ℂ X]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) (hε : ε * ε = 1) (i₀ : I) :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((halfRepresentation F ε).comp (residualInclusion i₀))
      ((halfRepresentation F ε).comp (residualInclusion i₀))) = 1 := by
  let := residual_half_irreducible F he ε hε i₀
  exact Representation.IsIrreducible.finrank_intertwiningMap_self _

/-- The two residual half-spin restrictions are joined by a unique intertwiner up to scalar. -/
theorem residual_half_hom_finrank [FiniteDimensional ℂ X]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) (hε : ε * ε = 1) (i₀ : I) :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((halfRepresentation F ε).comp (residualInclusion i₀))
      ((halfRepresentation F (-ε)).comp (residualInclusion i₀))) = 1 := by
  let ρ := (halfRepresentation F ε).comp (residualInclusion i₀)
  let σ := (halfRepresentation F (-ε)).comp (residualInclusion i₀)
  let e := residualHalfEquiv F he ε i₀
  let E : Representation.IntertwiningMap ρ ρ ≃ₗ[ℂ] Representation.IntertwiningMap ρ σ :=
    { toFun f := e.toIntertwiningMap.comp f
      invFun f := e.symm.toIntertwiningMap.comp f
      left_inv f := by ext x; exact congrArg Subtype.val (e.symm_apply_apply (f x))
      right_inv f := by ext x; exact congrArg Subtype.val (e.apply_symm_apply (f x))
      map_add' f g := by ext x; exact congrArg Subtype.val (e.map_add (f x) (g x))
      map_smul' c f := by ext x; exact congrArg Subtype.val (e.map_smul c (f x)) }
  rw [← E.finrank_eq]
  exact residual_half_end_finrank F he ε hε i₀

end ClassicalFPP.SpinClifford
