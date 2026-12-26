import ClassicalFPP.SectionFiveCompactSymplecticRealForm

/-! Complexification of the actual skew-Hermitian symplectic matrix real form. -/

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "k" => compactSymplecticRealForm I

def compactSymplecticComplexificationMap : (ℂ ⊗[ℝ] k) →ₗ⁅ℂ⁆ g where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (k →ₗ[ℝ] g)).flip (k).incl.toLinearMap)
  map_lie' {x y} := by
    let f : (ℂ ⊗[ℝ] k) →ₗ[ℂ] g := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (k →ₗ[ℝ] g)).flip (k).incl.toLinearMap)
    have hf (c : ℂ) (X : k) : f (c ⊗ₜ[ℝ] X) = c • (X : g) := by simp [f]
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf]
        change (a * b) • ⁅(X : g), (Y : g)⁆ = ⁅a • (X : g), b • (Y : g)⁆
        rw [smul_lie, lie_smul, smul_smul]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

@[simp] theorem compactSymplecticComplexificationMap_tmul (c : ℂ) (X : k) :
    compactSymplecticComplexificationMap (c ⊗ₜ[ℝ] X) = c • (X : g) := by
  change (TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (k →ₗ[ℝ] g)).flip (k).incl.toLinearMap)) (c ⊗ₜ[ℝ] X) = _
  simp

theorem compactSymplecticComplexificationMap_bijective :
    Function.Bijective (compactSymplecticComplexificationMap (I := I)) := by
  constructor
  · apply (injective_iff_map_eq_zero compactSymplecticComplexificationMap).mpr
    intro x hx
    let X := complexificationPart Complex.reLm x
    let Y := complexificationPart Complex.imLm x
    have he : x = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts x
    rw [he, map_add, compactSymplecticComplexificationMap_tmul,
      compactSymplecticComplexificationMap_tmul, one_smul] at hx
    have hxv : (X : g).val + Complex.I • (Y : g).val = 0 := congrArg (fun Z : g ↦ Z.val) hx
    have hXstar := (compactSymplecticRealForm_mem (X : g)).mp X.property
    have hYstar := (compactSymplecticRealForm_mem (Y : g)).mp Y.property
    have hc := congrArg Matrix.conjTranspose hxv
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hXstar, hYstar,
      Matrix.conjTranspose_zero, Complex.star_def, Complex.conj_I] at hc
    have hXv : (X : g).val = 0 := by
      have h2 : (2 : ℂ) • (X : g).val = 0 := by
        calc
          (2 : ℂ) • (X : g).val = ((X : g).val + Complex.I • (Y : g).val) -
              (-(X : g).val + (-Complex.I) • (-(Y : g).val)) := by module
          _ = 0 := by rw [hxv, hc, sub_self]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hYv : (Y : g).val = 0 := by
      rw [hXv, zero_add] at hxv
      exact (smul_eq_zero.mp hxv).resolve_left Complex.I_ne_zero
    have hX : X = 0 := Subtype.ext (Subtype.ext hXv)
    have hY : Y = 0 := Subtype.ext (Subtype.ext hYv)
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro Z
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] compactSymplecticRealPart Z +
      Complex.I ⊗ₜ[ℝ] compactSymplecticImagPart Z, ?_⟩
    rw [map_add, compactSymplecticComplexificationMap_tmul,
      compactSymplecticComplexificationMap_tmul, one_smul]
    exact compactSymplectic_parts Z

def compactSymplecticComplexification : (ℂ ⊗[ℝ] k) ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective compactSymplecticComplexificationMap compactSymplecticComplexificationMap_bijective

@[simp] theorem compactSymplecticComplexification_tmul (c : ℂ) (X : k) :
    compactSymplecticComplexification (c ⊗ₜ[ℝ] X) = c • (X : g) :=
  compactSymplecticComplexificationMap_tmul c X

end ClassicalFPP.SectionFive
