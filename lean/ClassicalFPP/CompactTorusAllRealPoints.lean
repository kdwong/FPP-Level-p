import ClassicalFPP.CompactTorusCharacters
import ClassicalFPP.CompactTorusSpectrum

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

namespace ClassicalFPP.CompactTorus

variable (d : Type)

set_option quotPrecheck false

local notation "M" => d → ℤ
local notation "A₀" => realAlgebra M
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ

/-- A real point, extended to the Laurent algebra by the canonical descended equivalence. -/
def liftedPoint (p : A₀ →ₐ[ℝ] ℝ) : AddMonoidAlgebra ℂ M →ₐ[ℂ] ℂ :=
  (complexPoint A₀ p).comp (realBaseChange M).symm.toAlgEquiv.toAlgHom

@[simp] theorem liftedPoint_baseChange (p : A₀ →ₐ[ℝ] ℝ) (x : A) :
    liftedPoint d p (realBaseChange M x) = complexPoint A₀ p x := by
  simp only [liftedPoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    BialgEquiv.coe_toAlgEquiv, BialgEquiv.symm_apply_apply]

@[simp] theorem liftedPoint_coe (p : A₀ →ₐ[ℝ] ℝ) (a : A₀) :
    liftedPoint d p (a : AddMonoidAlgebra ℂ M) = (p a : ℂ) := by
  have h := liftedPoint_baseChange d p ((1 : ℂ) ⊗ₜ[ℝ] a)
  simpa only [realBaseChange_tmul, one_smul, complexPoint_tmul, one_mul] using h

/-- Real points intertwine the descended involution with complex conjugation. -/
theorem liftedPoint_semilinear_conj (p : A₀ →ₐ[ℝ] ℝ) (a : AddMonoidAlgebra ℂ M) :
    liftedPoint d p (Langlands.Tori.semilinearAut ℝ ℂ M (latticeAction M) Complex.conjAe a) =
      conj (liftedPoint d p a) := by
  obtain ⟨x, rfl⟩ := (realBaseChange M).surjective a
  change liftedPoint d p (Langlands.Tori.semilinearAut ℝ ℂ M (latticeAction M) Complex.conjAe
    ((realBaseChange M).toAlgEquiv x)) = conj (liftedPoint d p ((realBaseChange M).toAlgEquiv x))
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    simp only [BialgEquiv.coe_toAlgEquiv, realBaseChange_tmul, Langlands.Tori.semilinearAut_smul,
      a.property Complex.conjAe, map_smul, liftedPoint_coe, smul_eq_mul,
      Complex.conjAe_coe, map_mul, Complex.conj_ofReal]

/-- Every Laurent character has unit modulus at a real point of the compact form. -/
theorem liftedPoint_monomial_norm (p : A₀ →ₐ[ℝ] ℝ) (m : M) :
    ‖liftedPoint d p (AddMonoidAlgebra.single m 1)‖ = 1 := by
  have hc : liftedPoint d p (AddMonoidAlgebra.single (-m) 1) =
      conj (liftedPoint d p (AddMonoidAlgebra.single m 1)) := by
    simpa only [Langlands.Tori.semilinearAut_single, latticeAction_conj, map_one] using
      liftedPoint_semilinear_conj d p (AddMonoidAlgebra.single m 1)
  have hz : liftedPoint d p (AddMonoidAlgebra.single m 1) *
      conj (liftedPoint d p (AddMonoidAlgebra.single m 1)) = 1 := by
    rw [← hc, ← map_mul]
    simp [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
  have hn := congrArg norm hz
  simp only [norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (liftedPoint d p (AddMonoidAlgebra.single m 1))]

variable [Fintype d]

/-- Every real point of the compact torus algebra is a Fourier evaluation. -/
theorem realPointHom_surjective : Function.Surjective (realPointHom d) := by
  classical
  intro p
  obtain ⟨t, ht⟩ := exists_evaluation_of_norm_one d (liftedPoint d p.ofConv)
    (fun i ↦ liftedPoint_monomial_norm d p.ofConv (Pi.single i 1))
  refine ⟨.ofAdd t, ?_⟩
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  apply Complex.ofReal_injective
  change (realEvaluation d t a : ℂ) = (p.ofConv a : ℂ)
  rw [realEvaluation_complex, ← liftedPoint_coe d p.ofConv a]
  exact DFunLike.congr_fun ht (a : AddMonoidAlgebra ℂ M)

/-- The Fourier torus exhausts the original real spectrum points. -/
theorem spectrumPointHom_surjective : Function.Surjective (spectrumPointHom d) :=
  (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).surjective.comp (realPointHom_surjective d)

/-- The original real spectrum-point group is the compact torus. -/
def spectrumPointEquiv : Multiplicative (UnitAddTorus d) ≃* K :=
  MulEquiv.ofBijective (spectrumPointHom d)
    ⟨spectrumPointHom_injective d, spectrumPointHom_surjective d⟩

private local instance : TopologicalSpace K := realPointsTopology X
private local instance : T2Space K := realPoints_t2Space X

/-- The group identification preserves the original regular-function topology in both directions. -/
def spectrumPointHomeomorph : Multiplicative (UnitAddTorus d) ≃ₜ K :=
  Continuous.homeoOfEquivCompactToT2 (f := (spectrumPointEquiv d).toEquiv)
    (continuous_spectrumPointHom d)

@[simp] theorem spectrumPointHomeomorph_apply (t : Multiplicative (UnitAddTorus d)) :
    spectrumPointHomeomorph d t = spectrumPointHom d t := rfl

theorem realPoints_compactSpace : CompactSpace K := (spectrumPointHomeomorph d).compactSpace

theorem compactSubgroup_eq_top : compactSubgroup d = (⊤ : Subgroup K) := by
  apply top_unique
  intro p _
  exact spectrumPointHom_surjective d p

end ClassicalFPP.CompactTorus
