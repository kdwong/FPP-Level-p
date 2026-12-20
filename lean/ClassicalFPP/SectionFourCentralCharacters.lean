import ClassicalFPP.SectionFourLineCharacters

/-! Exhaustion of the coordinate-sign characters in the actual exterior power. -/

noncomputable section
open Module Set Langlands.RealCoveringGroups
open scoped BigOperators Classical

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "W[" k "]" => (⋀[ℂ]^k (I → ℂ))
local notation "b[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ I)

/-- Every character occurring in the exterior power is the product of exactly
the prescribed number of distinct coordinate characters. -/
theorem exteriorLineSign_eigencharacter {k : ℕ} (χ : (I → ℤˣ) →* ℂ)
    (v : W[k]) (hv : v ≠ 0)
    (heigen : ∀ ε, exteriorLineSignAction k ε v = χ ε • v) :
    ∃! S : powersetCard I k, χ = lineSignCharacter S.val := by
  have hcoord : ∃ S, b[k].coord S v ≠ 0 := by
    by_contra! h
    apply hv
    apply b[k].repr.injective
    ext S
    change b[k].coord S v = b[k].coord S 0
    simpa only [map_zero] using h S
  obtain ⟨S, hS⟩ := hcoord
  have hχ : χ = lineSignCharacter S.val := by
    apply MonoidHom.ext
    intro ε
    have h := congrArg (b[k].coord S) (heigen ε)
    rw [exteriorLineSign_coordinate, map_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ hS h).symm
  refine ⟨S, hχ, ?_⟩
  intro T hT
  by_contra hTS
  obtain ⟨ε, hε⟩ := lineSignCharacter_distinct
    (show T.val ≠ S.val from fun h ↦ hTS (Subtype.ext h))
  exact hε (DFunLike.congr_fun (hT.symm.trans hχ) ε)

end ClassicalFPP.SectionFour
