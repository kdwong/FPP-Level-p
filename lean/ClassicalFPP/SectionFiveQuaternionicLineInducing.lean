import ClassicalFPP.SectionFiveQuaternionicComplex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The inducing representation `Sym^k(C²) Nrd^x` on the quaternionic multiplicative group. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

private def scalarTwist {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := χ g • ρ g
  map_one' := by simp only [map_one, one_smul]
  map_mul' g h := by
    ext v
    simp only [map_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    rw [mul_comm (χ g) (χ h)]

/-- Left multiplication on the quaternionic line, regarded as a
two-dimensional complex space with scalars acting on the right. -/
def quaternionicLineLeft : Representation ℂ ℍˣ ℍ where
  toFun q :=
    { toFun := fun v ↦ (q : ℍ) * v
      map_add' := mul_add (q : ℍ)
      map_smul' := by
        intro z v
        change (q : ℍ) * (v * Quaternion.coeComplex z) =
          ((q : ℍ) * v) * Quaternion.coeComplex z
        exact (mul_assoc _ _ _).symm }
  map_one' := by
    apply LinearMap.ext
    intro v
    exact one_mul v
  map_mul' q r := by
    apply LinearMap.ext
    intro v
    exact mul_assoc (q : ℍ) (r : ℍ) v

private def quaternionicInverseNorm : ℍˣ →* ℂ where
  toFun q := ((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ)
  map_one' := by simp
  map_mul' q r := by simp [norm_mul, mul_comm]

/-- The quaternionic defining action extended trivially on positive
real scalar units: `q` acts by left multiplication by `q/|q|`. -/
def quaternionicLineNormalizedLeft : Representation ℂ ℍˣ ℍ :=
  scalarTwist quaternionicInverseNorm quaternionicLineLeft

theorem quaternionicLineNormalizedLeft_apply (q : ℍˣ) (v : ℍ) :
    quaternionicLineNormalizedLeft q v = ((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ) • ((q : ℍ) * v) := rfl

/-- The reduced quaternionic norm, with values in the nonnegative reals. -/
def quaternionicReducedNormNN : ℍˣ →* NNReal where
  toFun q := ‖(q : ℍ)‖₊ ^ 2
  map_one' := by simp
  map_mul' q r := by simp only [Units.val_mul, nnnorm_mul, mul_pow]

/-- The complex scalar character `Nrd^x`, with `Nrd(q)=|q|²`. -/
def quaternionicReducedNormPower (x : ℝ) : ℍˣ →* ℂ where
  toFun q := (((quaternionicReducedNormNN q) ^ x : NNReal) : ℝ)
  map_one' := by simp
  map_mul' q r := by simp only [map_mul, NNReal.mul_rpow, NNReal.coe_mul, Complex.ofReal_mul]

theorem quaternionicReducedNormPower_apply (x : ℝ) (q : ℍˣ) :
    quaternionicReducedNormPower x q = (((‖(q : ℍ)‖ ^ 2) ^ x : ℝ) : ℂ) := by
  change (((((quaternionicReducedNormNN q) ^ x : NNReal) : ℝ)) : ℂ) = _
  rw [NNReal.coe_rpow]
  rfl

/-- The compact symmetric-power representation, extended trivially on
positive real scalar units. The complex quaternionic line has dimension two. -/
def quaternionicLineSymmetricPower (k : ℕ) : Representation ℂ ℍˣ (Sym[ℂ]^k ℍ) :=
  (exists_symmetricPower_representation quaternionicLineNormalizedLeft k).choose

instance quaternionicLineSymmetricPower_finite (k : ℕ) : Module.Finite ℂ (Sym[ℂ]^k ℍ) :=
  Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) ℍ)
    (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) ℍ))

/-- The actual quaternionic line coefficient in Proposition 5.2. -/
def quaternionicLineInducing (k : ℕ) (x : ℝ) : Representation ℂ ℍˣ (Sym[ℂ]^k ℍ) :=
  scalarTwist (quaternionicReducedNormPower x) (quaternionicLineSymmetricPower k)

theorem quaternionicLineInducing_tprod (k : ℕ) (x : ℝ) (q : ℍˣ) (v : Fin k → ℍ) :
    quaternionicLineInducing k x q (SymmetricPower.tprod ℂ v) =
      quaternionicReducedNormPower x q •
        SymmetricPower.tprod ℂ (fun i ↦ ((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ) • ((q : ℍ) * v i)) := by
  change quaternionicReducedNormPower x q •
    quaternionicLineSymmetricPower k q (SymmetricPower.tprod ℂ v) = _
  have hσ : quaternionicLineSymmetricPower k q (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (quaternionicLineNormalizedLeft q ∘ v) :=
    (exists_symmetricPower_representation quaternionicLineNormalizedLeft k).choose_spec q v
  rw [hσ]
  rfl

/-- On norm-one quaternionic units the continuous exponent disappears,
and the coefficient is the ordinary symmetric power of the defining action. -/
theorem quaternionicLineInducing_tprod_of_norm_one (k : ℕ) (x : ℝ)
    (q : ℍˣ) (hq : ‖(q : ℍ)‖ = 1) (v : Fin k → ℍ) :
    quaternionicLineInducing k x q (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (fun i ↦ (q : ℍ) * v i) := by
  have hn : ‖(q : ℍ)‖₊ = 1 := by ext; exact hq
  rw [quaternionicLineInducing_tprod]
  simp only [quaternionicReducedNormPower, quaternionicReducedNormNN, MonoidHom.coe_mk,
    OneHom.coe_mk, hn, one_pow, NNReal.one_rpow, NNReal.coe_one, Complex.ofReal_one,
    one_smul, hq, inv_one]

/-- Positive real scalar units act trivially in the normalized defining
representation. -/
theorem quaternionicLineNormalizedLeft_positive_real
    (q : ℍˣ) (r : ℝ) (hr : 0 < r) (hq : (q : ℍ) = (r : ℍ)) :
    quaternionicLineNormalizedLeft q = 1 := by
  apply LinearMap.ext
  intro v
  rw [quaternionicLineNormalizedLeft_apply, hq, Quaternion.norm_coe,
    Real.norm_eq_abs, abs_of_pos hr, endQuaternionComplex_smul, Quaternion.coeComplex_coe]
  change (r : ℍ) * v * ((r⁻¹ : ℝ) : ℍ) = v
  rw [Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hr), one_smul]

theorem quaternionicLineSymmetricPower_positive_real (k : ℕ)
    (q : ℍˣ) (r : ℝ) (hr : 0 < r) (hq : (q : ℍ) = (r : ℍ)) :
    quaternionicLineSymmetricPower k q = 1 := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) ℍ)
  intro v
  have hσ : quaternionicLineSymmetricPower k q (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (quaternionicLineNormalizedLeft q ∘ v) :=
    (exists_symmetricPower_representation quaternionicLineNormalizedLeft k).choose_spec q v
  rw [hσ, quaternionicLineNormalizedLeft_positive_real q r hr hq]
  rfl

/-- The positive real centre acts by exactly `Nrd^x`, independently of
the compact highest degree `k`. -/
theorem quaternionicLineInducing_positive_real (k : ℕ) (x : ℝ)
    (q : ℍˣ) (r : ℝ) (hr : 0 < r) (hq : (q : ℍ) = (r : ℍ)) (v : Sym[ℂ]^k ℍ) :
    quaternionicLineInducing k x q v = (((r ^ 2) ^ x : ℝ) : ℂ) • v := by
  change quaternionicReducedNormPower x q • (quaternionicLineSymmetricPower k q v) = _
  rw [quaternionicLineSymmetricPower_positive_real k q r hr hq, Module.End.one_apply,
    quaternionicReducedNormPower_apply, hq, Quaternion.norm_coe,
    Real.norm_eq_abs, abs_of_pos hr]

end ClassicalFPP.SectionFive
