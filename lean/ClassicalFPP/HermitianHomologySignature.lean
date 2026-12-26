import ClassicalFPP.HermitianHomologySpecialization
import ClassicalFPP.HomologySignatureIndex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

noncomputable section

open CategoryTheory QuadraticForm

namespace ClassicalFPP

private theorem hermitianRealPart_ker_eq_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hsep : b.SeparatingLeft) :
    (hermitianRealPart b).ker = ⊥ := by
  rw [← LinearMap.separatingLeft_iff_ker_eq_bot]
  intro v hv
  apply hsep v
  intro w
  apply Complex.ext
  · exact hv w
  · simpa using hv (Complex.I • w)

private theorem hermitianRealPart_toQuadraticMap_radical {V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hsep : b.SeparatingLeft) :
    (hermitianRealPart b).toQuadraticMap.radical = ⊥ := by
  have hs (x y : V) : hermitianRealPart b x y = hermitianRealPart b y x := by
    simpa using congrArg Complex.re (hb.eq x y)
  rw [QuadraticMap.radical_eq_ker_associated, QuadraticMap.associated_left_inverse _ hs]
  exact hermitianRealPart_ker_eq_bot b hsep

/-- For a finite-dimensional short complex with perfect outer pairing, the real
inertia indices of its middle Hermitian form each exceed those on homology by
the real dimension of the boundaries. -/
theorem homologyHermitianForm_inertia
    (S : ShortComplex (ModuleCat ℂ)) [FiniteDimensional ℂ S.X₂]
    (b : S.X₂ →ₗ⋆[ℂ] S.X₂ →ₗ[ℂ] ℂ) (hb : b.IsSymm) (hsep : b.SeparatingLeft)
    (e : S.X₁ →ₗ⋆[ℂ] S.X₃ →ₗ[ℂ] ℂ) (hperf : Function.Surjective e)
    (h : ∀ x z, b (S.f x) z = e x (S.g z)) :
    let d := Module.finrank ℝ (LinearMap.range S.moduleCatToCycles)
    let Q := (hermitianRealPart b).toQuadraticMap
    let H := (hermitianRealPart (homologyHermitianForm S b hb e h)).toQuadraticMap
    sigPos Q = sigPos H + d ∧ sigNeg Q = sigNeg H + d := by
  let Z := LinearMap.ker S.g.hom
  let B := LinearMap.range S.moduleCatToCycles
  let Zr := Z.restrictScalars ℝ
  let Br := B.restrictScalars ℝ
  let C := hermitianRealPart b
  let H := homologyHermitianForm S b hb e h
  let : FiniteDimensional ℂ S.homology :=
    FiniteDimensional.of_surjective (moduleCycleClass S) (moduleCycleClass_surjective S)
  have horth : C.orthogonal Zr = Br.map Zr.subtype := by
    ext v
    constructor
    · intro hv
      have hann : b v ∈ Z.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro w hw
        have hre (z : S.X₂) (hz : z ∈ Z) : (b v z).re = 0 := by
          have hh := LinearMap.BilinForm.mem_orthogonal_iff.mp hv z hz
          rw [show (b v z).re = (b z v).re by simpa using congrArg Complex.re (hb.eq v z)]
          exact hh
        apply Complex.ext
        · exact hre w hw
        · simpa using hre (Complex.I • w) (Z.smul_mem Complex.I hw)
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
      obtain ⟨w, hw⟩ := hann
      obtain ⟨x, hx⟩ := hperf w
      have hvx : v = S.f x := by
        apply sub_eq_zero.mp
        apply hsep
        intro z
        have he := LinearMap.congr_fun hw z
        change w (S.g z) = b v z at he
        rw [map_sub, LinearMap.sub_apply, h, hx, he, sub_self]
      refine ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, ?_⟩
      exact hvx.symm
    · rintro ⟨z, ⟨x, hx⟩, rfl⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro w hw
      change (b w z.val).re = 0
      have he : (b w z.val).re = (b z.val w).re := by
        simpa using congrArg Complex.re (hb.eq w z.val)
      have hz : z.val = S.f x := by
        rw [← hx]
        rfl
      rw [he, hz, h, show S.g w = 0 from hw, map_zero, Complex.zero_re]
  have hdimOrth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := C) Zr
  rw [show C.ker = ⊥ from hermitianRealPart_ker_eq_bot b hsep,
    inf_bot_eq, finrank_bot, add_zero, horth] at hdimOrth
  have hdimB : Module.finrank ℝ ↥Br = Module.finrank ℝ ↥(Br.map Zr.subtype) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Zr.subtype Zr.injective_subtype Br)
  have hdimZ : Module.finrank ℝ ↥Zr + Module.finrank ℝ ↥B = Module.finrank ℝ S.X₂ := by
    rw [← hdimB] at hdimOrth
    exact hdimOrth
  have hquot := B.finrank_quotient_add_finrank
  have hH : Module.finrank ℂ S.homology = Module.finrank ℂ (↥Z ⧸ B) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank ℂ (↥Z ⧸ B) + Module.finrank ℂ ↥B = Module.finrank ℂ ↥Z at hquot
  rw [← hH] at hquot
  have hdimH : Module.finrank ℝ S.homology + 2 * Module.finrank ℝ ↥B =
      Module.finrank ℝ S.X₂ := by
    rw [finrank_real_of_complex S.homology, finrank_real_of_complex ↥B]
    have hz : Module.finrank ℝ ↥Zr = 2 * Module.finrank ℂ ↥Z :=
      finrank_real_of_complex ↥Z
    rw [hz, finrank_real_of_complex ↥B] at hdimZ
    omega
  exact signature_indices_of_isotropic_reduction C.toQuadraticMap
    (hermitianRealPart H).toQuadraticMap Zr ((moduleCycleClass S).restrictScalars ℝ)
    (fun z ↦ congrArg Complex.re (homologyHermitianForm_apply_class S b hb e h z z))
    (hermitianRealPart_toQuadraticMap_radical b hb hsep)
    (hermitianRealPart_toQuadraticMap_radical H (homologyHermitianForm_isSymm S b hb e h)
      (homologyHermitianForm_nondegenerate_of_perfect S b hb e h hsep hperf).1)
    _ hdimZ hdimH

end ClassicalFPP

