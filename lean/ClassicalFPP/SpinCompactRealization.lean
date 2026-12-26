import ClassicalFPP.SpinCompactTransition

noncomputable section

open Representation

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
  (he : Even (Fintype.card I)) (ε : ℂ) (i₀ : I)
  (σ : Representation ℂ (spinGroup (residualForm i₀)) Y)
  (φ : Representation.Equiv ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) σ)

local instance compactRealizationAddCommGroup
    (S : Subrepresentation (coind (residualInclusion i₀) σ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := coindV (residualInclusion i₀) σ) S.toSubmodule

variable
  (W : Subrepresentation (coind (residualInclusion i₀) σ))
  (hW : ∀ v, endSectionMap F he ε i₀ σ φ 1 v ∈ W.toSubmodule)

/-- The calculated transition belongs to any compact realization containing its orbit sections. -/
def endSectionMapOn (x : ℂ) : IntertwiningMap (halfRepresentation F ε) W.toRepresentation := by
  refine ⟨(endSectionMap F he ε i₀ σ φ x).toLinearMap.codRestrict W.toSubmodule ?_, ?_⟩
  · intro v
    rw [endSectionMap_eq F he ε i₀ σ φ x]
    exact W.toSubmodule.smul_mem x (hW v)
  · intro k
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (endSectionMap F he ε i₀ σ φ x).isIntertwining _ _ k v

theorem endSectionMapOn_eq (x : ℂ) :
    endSectionMapOn F he ε i₀ σ φ W hW x = x • endSectionMapOn F he ε i₀ σ φ W hW 1 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun T : IntertwiningMap (halfRepresentation F ε)
    (coind (residualInclusion i₀) σ) ↦ T v) (endSectionMap_eq F he ε i₀ σ φ x)

theorem endSectionMapOn_ne_zero (hε : ε * ε = 1) {x : ℂ} (hx : x ≠ 0) :
    endSectionMapOn F he ε i₀ σ φ W hW x ≠ 0 := by
  intro h
  apply endSectionMap_ne_zero F he ε i₀ σ φ hε hx
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (congrArg (fun T : IntertwiningMap (halfRepresentation F ε) W.toRepresentation ↦ T v) h)

/-- An opposite-parameter relation gives the sign on the full compact map in the actual realization. -/
theorem endSectionMapOn_intertwiner_neg
    (W' : Subrepresentation (coind (residualInclusion i₀) σ))
    (hW' : ∀ v, endSectionMap F he ε i₀ σ φ 1 v ∈ W'.toSubmodule)
    (x : ℂ) (hx : x ≠ 0) (J : IntertwiningMap W.toRepresentation W'.toRepresentation)
    (hJ : J.comp (endSectionMapOn F he ε i₀ σ φ W hW x) =
      endSectionMapOn F he ε i₀ σ φ W' hW' (-x)) :
    J.comp (endSectionMapOn F he ε i₀ σ φ W hW 1) =
      -endSectionMapOn F he ε i₀ σ φ W' hW' 1 := by
  rw [endSectionMapOn_eq F he ε i₀ σ φ W hW x,
    endSectionMapOn_eq F he ε i₀ σ φ W' hW' (-x), IntertwiningMap.comp_smul] at hJ
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext k
  have h := congrArg (fun T : IntertwiningMap (halfRepresentation F ε) W'.toRepresentation ↦
    (T v).val.val k) hJ
  change x • (J (endSectionMapOn F he ε i₀ σ φ W hW 1 v)).val.val k =
    (-x) • (endSectionMapOn F he ε i₀ σ φ W' hW' 1 v).val.val k at h
  change (J (endSectionMapOn F he ε i₀ σ φ W hW 1 v)).val.val k =
    -(endSectionMapOn F he ε i₀ σ φ W' hW' 1 v).val.val k
  have hc := congrArg (fun y : Y ↦ x⁻¹ • y) h
  simpa only [smul_neg, smul_smul, mul_neg, inv_mul_cancel₀ hx, neg_smul, one_smul] using hc

end ClassicalFPP.SpinClifford
