import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import ClassicalFPP.SpinResidualIrreducible

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
  (he : Even (Fintype.card I)) (ε : ℂ) (i₀ : I)
  (σ : Representation ℂ (spinGroup (residualForm i₀)) Y)
  (φ : Representation.Equiv ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) σ)

/-- A nonzero occurrence supplies the actual inducing-fibre identification by evaluation. -/
def evaluationFibreEquiv (hε : ε * ε = 1) [IsIrreducible σ]
    (T : IntertwiningMap (halfRepresentation F (-ε)) (coind (residualInclusion i₀) σ)) (hT : T ≠ 0) :
    Representation.Equiv ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) σ := by
  letI := residual_half_irreducible F he (-ε) (by simpa only [neg_mul, mul_neg, neg_neg] using hε) i₀
  exact CompactSections.fibreEquivOfOccurrence (residualInclusion i₀) (halfRepresentation F (-ε)) σ T hT

@[simp] theorem evaluationFibreEquiv_apply (hε : ε * ε = 1) [IsIrreducible σ]
    (T : IntertwiningMap (halfRepresentation F (-ε)) (coind (residualInclusion i₀) σ)) (hT : T ≠ 0)
    (v : chirality F.toAlgHom (-ε)) : evaluationFibreEquiv F he ε i₀ σ hε T hT v = (T v).val 1 := rfl

/-- The source fibre identification is the chosen opposite-half-spin identification after $c(e_0)$. -/
def fibreEquiv : Representation.Equiv
    ((halfRepresentation F ε).comp (residualInclusion i₀)) σ :=
  (residualHalfEquiv F he ε i₀).trans φ

def endFibreMap (x : ℂ) : IntertwiningMap
    ((halfRepresentation F ε).comp (residualInclusion i₀)) σ :=
  x • (fibreEquiv F he ε i₀ σ φ).toIntertwiningMap

/-- The full Clifford end expression is the fibre map used in Frobenius reciprocity. -/
theorem endFibreMap_toLinearMap (x : ℂ) :
    (endFibreMap F he ε i₀ σ φ x).toLinearMap =
      endTransition F.toAlgHom he ε i₀ φ.toLinearEquiv.toLinearMap x := by
  rw [endTransition_eq]
  rfl

/-- The Frobenius lift of the calculated fibre map, with the chosen inducing isomorphism. -/
def endSectionMap (x : ℂ) :
    IntertwiningMap (halfRepresentation F ε) (coind (residualInclusion i₀) σ) :=
  (coinducedIntertwiningEquiv (residualInclusion i₀) (halfRepresentation F ε) σ).symm
    (endFibreMap F he ε i₀ σ φ x)

theorem endSectionMap_leftSection (x : ℂ) (v : chirality F.toAlgHom ε) (k : compactSpin I) :
    CompactSections.leftSection (residualInclusion i₀) σ (endSectionMap F he ε i₀ σ φ x v) k =
      x • φ (halfMultiplication F.toAlgHom he ε i₀ (halfRepresentation F ε k⁻¹ v)) := by
  rw [endSectionMap, CompactSections.leftSection_lift]
  rfl

/-- The entire compact intertwiner has scalar $x$, including all vectors and compact-group values. -/
theorem endSectionMap_eq (x : ℂ) :
    endSectionMap F he ε i₀ σ φ x = x • endSectionMap F he ε i₀ σ φ 1 := by
  simp only [endSectionMap, endFibreMap, map_smul, one_smul]

include he φ in
/-- The selected source half-spin has multiplicity one in the full compact coinduction. -/
theorem endMultiplicity_finrank [FiniteDimensional ℂ X] (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap (halfRepresentation F ε) (coind (residualInclusion i₀) σ)) = 1 := by
  let ρ := (halfRepresentation F ε).comp (residualInclusion i₀)
  let e := fibreEquiv F he ε i₀ σ φ
  let E : IntertwiningMap ρ ρ ≃ₗ[ℂ] IntertwiningMap ρ σ :=
    LinearEquiv.ofLinearMap (IntertwiningMap.llcomp ρ ρ σ e.toIntertwiningMap)
      (IntertwiningMap.llcomp ρ σ ρ e.symm.toIntertwiningMap)
      (by ext f v; exact e.apply_symm_apply (f v))
      (by ext f v; exact congrArg Subtype.val (e.symm_apply_apply (f v)))
  rw [(coinducedIntertwiningEquiv (residualInclusion i₀) (halfRepresentation F ε) σ).finrank_eq,
    ← E.finrank_eq]
  exact residual_half_end_finrank F he ε hε i₀

/-- The calculated identity at the identity element identifies the whole compact map. -/
theorem eq_endSectionMap_of_evaluation (x : ℂ)
    (T : IntertwiningMap (halfRepresentation F ε) (coind (residualInclusion i₀) σ))
    (hT : ∀ v, (T v).val 1 = endTransition F.toAlgHom he ε i₀ φ.toLinearEquiv.toLinearMap x v) :
    T = endSectionMap F he ε i₀ σ φ x := by
  apply CompactSections.intertwiner_eq_of_evaluation (residualInclusion i₀) (halfRepresentation F ε) σ
  intro v
  rw [hT]
  change endTransition F.toAlgHom he ε i₀ φ.toLinearEquiv.toLinearMap x v =
    endFibreMap F he ε i₀ σ φ x (halfRepresentation F ε 1 v)
  rw [map_one, Module.End.one_apply]
  exact LinearMap.congr_fun (endFibreMap_toLinearMap F he ε i₀ σ φ x).symm v

theorem endSectionMap_ne_zero (hε : ε * ε = 1) {x : ℂ} (hx : x ≠ 0) :
    endSectionMap F he ε i₀ σ φ x ≠ 0 := by
  let : Nonempty I := ⟨i₀⟩
  let : Nontrivial (chirality F.toAlgHom ε) :=
    nontrivial_evenCliffordVolumeEigenspace (form I) (Pi.basisFun ℂ I) form_ortho F he
      (normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I) form_ortho form_coordinate) ε hε
  have hf : (fibreEquiv F he ε i₀ σ φ).toIntertwiningMap ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : chirality F.toAlgHom ε)
    have heq := congrArg (fun f : IntertwiningMap
      ((halfRepresentation F ε).comp (residualInclusion i₀)) σ ↦ f v) h
    apply hv
    apply (fibreEquiv F he ε i₀ σ φ).injective
    exact heq.trans (map_zero _).symm
  intro h
  have hc := congrArg (coinducedIntertwiningEquiv (residualInclusion i₀) (halfRepresentation F ε) σ) h
  simp only [endSectionMap, LinearEquiv.apply_symm_apply, map_zero] at hc
  exact smul_ne_zero hx hf hc

end ClassicalFPP.SpinClifford
