import ClassicalFPP.CompactTorusPoints
import ClassicalFPP.CompactTorusRealForm
import ClassicalFPP.CompactRealPoints

noncomputable section

open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CompactTorus

universe u

variable (d : Type) [Fintype d]

local notation "M" => d → ℤ
local notation "A₀" => realAlgebra M
local notation "A" => ℂ ⊗[ℝ] A₀

/-- Evaluation intertwines conjugation with the descended semilinear involution. -/
theorem evaluation_semilinear_conj (t : UnitAddTorus d) (a : AddMonoidAlgebra ℂ M) :
    evaluation d t (Langlands.Tori.semilinearAut ℝ ℂ M (latticeAction M) Complex.conjAe a) =
      conj (evaluation d t a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single m z =>
    simp only [Langlands.Tori.semilinearAut_single, latticeAction_conj,
      evaluation_single, Complex.conjAe_coe, UnitAddTorus.mFourier_neg, map_mul]

private theorem evaluation_real (t : UnitAddTorus d) (a : A₀) :
    conj (evaluation d t (a : AddMonoidAlgebra ℂ M)) = evaluation d t (a : AddMonoidAlgebra ℂ M) := by
  rw [← evaluation_semilinear_conj, a.property Complex.conjAe]

/-- The Fourier evaluations of the compact real coordinate algebra are real-valued. -/
def realEvaluation (t : UnitAddTorus d) : A₀ →ₐ[ℝ] ℝ where
  toFun a := (evaluation d t (a : AddMonoidAlgebra ℂ M)).re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    have ha := Complex.conj_eq_iff_im.mp (evaluation_real d t a)
    have hb := Complex.conj_eq_iff_im.mp (evaluation_real d t b)
    simp [Complex.mul_re, ha, hb]
  commutes' r := by
    change (evaluation d t (algebraMap ℂ (AddMonoidAlgebra ℂ M) (r : ℂ))).re = r
    simp [UnitAddTorus.mFourier_zero]

@[simp] theorem realEvaluation_complex (t : UnitAddTorus d) (a : A₀) :
    (realEvaluation d t a : ℂ) = evaluation d t (a : AddMonoidAlgebra ℂ M) :=
  Complex.conj_eq_iff_re.mp (evaluation_real d t a)

/-- Compact real torus evaluations separate the real coordinate algebra. -/
theorem realEvaluation_separating (a b : A₀)
    (h : ∀ t : UnitAddTorus d, realEvaluation d t a = realEvaluation d t b) : a = b := by
  apply Subtype.ext
  apply evaluation_separating d
  intro t
  simpa only [realEvaluation_complex] using congrArg Complex.ofReal (h t)

theorem continuous_realEvaluation (a : A₀) :
    Continuous (fun t : UnitAddTorus d ↦ realEvaluation d t a) :=
  Complex.continuous_re.comp (continuous_evaluation d (a : AddMonoidAlgebra ℂ M))

/-- Descended evaluation and canonical complexification agree under the existing Hopf equivalence. -/
theorem complexPoint_realEvaluation (t : UnitAddTorus d) :
    complexPoint A₀ (realEvaluation d t) = (evaluation d t).comp (realBaseChange M).toAlgEquiv.toAlgHom := by
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  change complexPoint A₀ (realEvaluation d t) ((1 : ℂ) ⊗ₜ[ℝ] a) =
    evaluation d t (realBaseChange M ((1 : ℂ) ⊗ₜ[ℝ] a))
  simp only [complexPoint_tmul, realBaseChange_tmul, one_smul, one_mul, realEvaluation_complex]

/-- The canonical complexifications of the actual real evaluations also separate. -/
theorem complexPoint_separating :
    RationalComodule.SeparatingPointFamily (fun t : UnitAddTorus d ↦ complexPoint A₀ (realEvaluation d t)) :=
  (RationalComodule.complexPointFamily_separating_iff (realEvaluation d)).mpr (realEvaluation_separating d)

omit [Fintype d] in
private theorem complexPointHom_injective : Function.Injective (RationalComodule.complexPointHom A₀) := by
  intro p q h
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  apply Complex.ofReal_injective
  have ha := congrArg (fun ε : WithConv (A →ₐ[ℂ] ℂ) ↦ ε ((1 : ℂ) ⊗ₜ[ℝ] a)) h
  simpa only [RationalComodule.complexPointHom_apply, complexPoint_tmul, one_mul] using ha

private def complexifiedPointHom : Multiplicative (UnitAddTorus d) →* WithConv (A →ₐ[ℂ] ℂ) where
  toFun t := toConv ((pointHom d t).ofConv.comp (realBaseChange M).toAlgEquiv.toAlgHom)
  map_one' := by
    apply WithConv.ext
    change (pointHom d 1).ofConv.comp (realBaseChange M).toAlgEquiv.toAlgHom = _
    rw [map_one]
    exact BialgHom.counitAlgHom_comp (realBaseChange M).toBialgHom
  map_mul' t s := by
    apply WithConv.ext
    change (pointHom d (t * s)).ofConv.comp (realBaseChange M).toAlgEquiv.toAlgHom = _
    rw [(pointHom d).map_mul]
    exact AlgHom.convMul_comp_bialgHom_distrib (pointHom d t) (pointHom d s) (realBaseChange M).toBialgHom

/-- The compact torus acts by genuine real Hopf-algebra points. -/
def realPointHom : Multiplicative (UnitAddTorus d) →* WithConv (A₀ →ₐ[ℝ] ℝ) where
  toFun t := toConv (realEvaluation d t.toAdd)
  map_one' := by
    apply complexPointHom_injective d
    change toConv (complexPoint A₀ (realEvaluation d 0)) = _
    rw [complexPoint_realEvaluation]
    exact (complexifiedPointHom d).map_one.trans (map_one (RationalComodule.complexPointHom A₀)).symm
  map_mul' t s := by
    apply complexPointHom_injective d
    rw [(RationalComodule.complexPointHom A₀).map_mul]
    change toConv (complexPoint A₀ (realEvaluation d (t * s).toAdd)) =
      toConv (complexPoint A₀ (realEvaluation d t.toAdd)) * toConv (complexPoint A₀ (realEvaluation d s.toAdd))
    simp only [complexPoint_realEvaluation]
    exact (complexifiedPointHom d).map_mul t s

@[simp] theorem realPointHom_apply (t : Multiplicative (UnitAddTorus d)) :
    (realPointHom d t).ofConv = realEvaluation d t.toAdd := rfl

end ClassicalFPP.CompactTorus
