import ClassicalFPP.SectionFiveQuaternionicRawSymmetricDifferential
import ClassicalFPP.SectionFiveQuaternionicNormCharacterDifferential
import ClassicalFPP.SectionFiveQuaternionicExternalDegreeCompensation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential

/-! The full actual differential of the literal quaternionic inducing line. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (k : ℕ) : Module ℝ (Sym[ℂ]^k (ℂ × ℂ)) :=
  Module.restrictScalars ℝ ℂ _
private local instance (k : ℕ) : IsScalarTower ℝ ℂ (Sym[ℂ]^k (ℂ × ℂ)) :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- The literal inducing representation equals the character twist of
the native raw symmetric representation on the same entire vector space. -/
theorem quaternionicLineComplexInducing_eq_rawTwist (k : ℕ) (x : ℝ) :
    quaternionicLineComplexInducing k x = scalarCharacterTwist
      (quaternionicReducedNormPower (x - (k : ℝ) / 2)).toHomUnits
      (quaternionicLineRawSymmetricPower k) := by
  apply MonoidHom.ext
  intro q
  rw [quaternionicLineComplexInducing_degree_compensation]
  change _ = quaternionicReducedNormPower (x - (k : ℝ) / 2) q •
    quaternionicLineRawSymmetricPower k q
  rw [quaternionicLineRawSymmetricPower_eq]

/-- The original coefficient sigma_k Nrd^x is smooth and finite dimensional. -/
theorem quaternionicLineComplexInducing_smooth (k : ℕ) (x : ℝ) :
    ∃ h : Module.Finite ℂ (Sym[ℂ]^k (ℂ × ℂ)),
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h (quaternionicLineComplexInducing k x) := by
  obtain ⟨h, hs⟩ := quaternionicLineRawSymmetricPower_smooth k
  refine ⟨h, ?_⟩
  rw [quaternionicLineComplexInducing_eq_rawTwist]
  exact isSmoothFiniteRepresentation_scalarCharacterTwist
    (quaternionicReducedNormPower (x - (k : ℝ) / 2)).toHomUnits
    (quaternionicReducedNormPower_smooth (x - (k : ℝ) / 2))
    h (quaternionicLineRawSymmetricPower k) hs

private theorem quaternionicReducedNormPower_exp_hasDerivAt
    (x : ℝ) (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) :
    HasDerivAt (fun t : ℝ ↦ quaternionicReducedNormPower x
      (lieGroupExp (I := 𝓘(ℝ, ℍ)) (t • Y)))
        ((x : ℂ) * (quaternionicLineLeftMatrix (LieGroups.unitsLieAlgebraEquiv Y)).trace) 0 := by
  let γ (t : ℝ) := lieGroupExp (I := 𝓘(ℝ, ℍ)) (t • Y)
  have hγ := contMDiff_lieGroupExp_smul Y
  have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hs := (quaternionicReducedNormPower_smooth x).comp hγ
  have hd := ((hs.mdifferentiableAt (x := 0) (by simp)).differentiableAt).hasDerivAt
  have he := mfderiv_comp_apply_of_eq (f := γ) (g := quaternionicReducedNormPower x)
    (x := (0 : ℝ))
    ((quaternionicReducedNormPower_smooth x).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) h₀ (1 : ℝ)
  rw [mfderiv_lieGroupExp_smul_zero, quaternionicReducedNormPower_differential_trace] at he
  rw [mfderiv_eq_fderiv] at he
  exact he ▸ hd

/-- On every tangent and every vector, the actual differential of the
original inducing line is the raw symmetric differential plus the
compensating reduced-norm trace character. -/
theorem quaternionicLineComplexInducing_differential (k : ℕ) (x : ℝ)
    (h : Module.Finite ℂ (Sym[ℂ]^k (ℂ × ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h (quaternionicLineComplexInducing k x))
    (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    finiteRepresentationDifferential h (quaternionicLineComplexInducing k x) hs Y z =
      symmetricPowerDerivation (finiteRepresentationDifferential inferInstance
        quaternionicLineComplexLeft quaternionicLineComplexLeft_smooth Y) k z +
      (((x : ℂ) - (k : ℂ) / 2) *
        (quaternionicLineLeftMatrix (LieGroups.unitsLieAlgebraEquiv Y)).trace) • z := by
  let R := quaternionicLineRawSymmetricPower k
  let χ := (quaternionicReducedNormPower (x - (k : ℝ) / 2)).toHomUnits
  have hR : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h R :=
    (quaternionicLineRawSymmetricPower_smooth k).choose_spec
  have hT := isSmoothFiniteRepresentation_scalarCharacterTwist χ
    (quaternionicReducedNormPower_smooth (x - (k : ℝ) / 2)) h R hR
  have he (ρ : Representation ℂ ℍˣ (Sym[ℂ]^k (ℂ × ℂ)))
      (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ℍ)) h ρ)
      (e : ρ = scalarCharacterTwist χ R) :
      finiteRepresentationDifferential h ρ hρ = finiteRepresentationDifferential h _ hT := by
    subst ρ
    rfl
  rw [he _ hs (quaternionicLineComplexInducing_eq_rawTwist k x)]
  let γ (t : ℝ) := lieGroupExp (I := 𝓘(ℝ, ℍ)) (t • Y)
  have hγ := contMDiff_lieGroupExp_smul Y
  have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hY : rootCompactGenerator γ h₀ = Y := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact mfderiv_lieGroupExp_smul_zero Y
  have hb := quaternionicReducedNormPower_exp_hasDerivAt (x - (k : ℝ) / 2) Y
  have ht := imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_apply
    χ h R hR hT γ hγ h₀ _ hb z
  rw [hY, imaginaryFiniteRepresentationDifferential_apply,
    imaginaryFiniteRepresentationDifferential_apply, ← smul_smul, ← smul_add] at ht
  have hd := smul_right_injective (Sym[ℂ]^k (ℂ × ℂ)) Complex.I_ne_zero ht
  change finiteRepresentationDifferential h (scalarCharacterTwist χ R) hT Y z =
    finiteRepresentationDifferential h R hR Y z + _ at hd
  rw [hd, quaternionicLineRawSymmetricPower_differential]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]

end ClassicalFPP.SectionFive
