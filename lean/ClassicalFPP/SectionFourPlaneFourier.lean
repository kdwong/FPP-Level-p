import ClassicalFPP.SectionFourPlaneProjectiveModes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.Subrepresentation

/-! Fourier coefficients of the original projective-line representation under rotations. -/

noncomputable section

open MeasureTheory AddCircle
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "T" => AddCircle (1 : ℝ)

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Pullback from the unit circle to the additive circle of period one. -/
def planeCirclePullback (f : C(Circle, ℂ)) : C(T, ℂ) :=
  f.comp ⟨toCircle, continuous_toCircle⟩

@[simp] theorem planeCirclePullback_apply (f : C(Circle, ℂ)) (x : T) :
    planeCirclePullback f x = f (toCircle x) :=
  rfl

private theorem rotation_apply (b : T) (f : planeBasedEvenFunctions) (x : T) :
    planeCirclePullback
        (planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle b)) f).val x =
      planeCirclePullback f (x - b) - planeCirclePullback f (-b) := by
  simp only [planeCirclePullback_apply, planeProjectiveFunctionRepresentation_apply, ← map_inv,
    planeProjectiveCircleMap_rotation, sub_eq_add_neg, toCircle_add, toCircle_neg, mul_one]
  rw [mul_comm]

private theorem fourier_translate (f : C(T, ℂ)) (b : T) (n : ℤ) :
    fourierCoeff (fun x ↦ f (x - b)) n = fourier (-n) b * fourierCoeff f n := by
  simp only [fourierCoeff, smul_eq_mul]
  calc
    (∫ x : T, fourier (-n) x * f (x - b) ∂haarAddCircle) =
        ∫ x : T, fourier (-n) (x + b) * f ((x + b) - b) ∂haarAddCircle :=
      (integral_add_right_eq_self (μ := (haarAddCircle : Measure T))
        (fun x ↦ fourier (-n) x * f (x - b)) b).symm
    _ = ∫ x : T, fourier (-n) b * (fourier (-n) x * f x) ∂haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [add_sub_cancel_right, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
      ring
    _ = _ := integral_const_mul _ _

private theorem fourier_const (c : ℂ) (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (fun _ : T ↦ c) n = 0 := by
  have h : (fun _ : T ↦ c) = c • (⇑(@fourier (1 : ℝ) 0)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, fourier_zero, mul_one]
  rw [h, fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_eq_of_ne hn, smul_zero]

/-- On every nonconstant Fourier coefficient the original rotation acts by
the character of the opposite index. -/
theorem fourierCoeff_planeProjective_rotation (f : planeBasedEvenFunctions) (b : T)
    (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (planeCirclePullback
      (planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle b)) f).val) n =
      fourier (-n) b * fourierCoeff (planeCirclePullback f.val) n := by
  let F := planeCirclePullback f.val
  have h : (⇑(planeCirclePullback
      (planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle b)) f).val)) =
      (fun x ↦ F (x - b)) + (fun _ ↦ -F (-b)) := by
    funext x
    rw [rotation_apply, Pi.add_apply]
    exact sub_eq_add_neg _ _
  rw [h, fourierCoeff.add, Pi.add_apply, fourier_const _ _ hn, add_zero, fourier_translate]
  · exact (F.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


/-- The Fourier coefficient of a based function, as a linear functional. -/
def planeProjectiveFourierCoeff (n : ℤ) : Module.Dual ℂ planeBasedEvenFunctions where
  toFun f := fourierCoeff (planeCirclePullback f.val) n
  map_add' f g := by
    change fourierCoeff ((planeCirclePullback f.val : T → ℂ) + (planeCirclePullback g.val : T → ℂ)) n = _
    rw [fourierCoeff.add, Pi.add_apply]
    all_goals
      exact Continuous.integrable_of_hasCompactSupport (map_continuous _)
        (HasCompactSupport.of_compactSpace _)
  map_smul' c f := by
    change fourierCoeff (c • (planeCirclePullback f.val : T → ℂ)) n = _
    rw [fourierCoeff.const_smul, RingHom.id_apply]

private theorem planeFourier_linearIndependent :
    LinearIndependent ℂ (fun n : ℤ ↦ (fourier n : T → ℂ)) := by
  have h : LinearIndependent ℂ (@fourier (1 : ℝ)) :=
    LinearIndependent.of_comp (ContinuousMap.toLp 2 (haarAddCircle : Measure T) ℂ).toLinearMap
      (@orthonormal_fourier (1 : ℝ) inferInstance).linearIndependent
  exact h.map' (ContinuousMap.coeFnLinearMap ℂ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)

/-- Only finitely many distinct Fourier characters can occur by
evaluating linear functionals on a fixed curve in a finite-dimensional
space. -/
theorem finite_of_fourier_dual_orbit {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : T → W) (Z : Set ℤ)
    (h : ∀ n ∈ Z, ∃ φ : Module.Dual ℂ W, ∀ b, φ (f b) = fourier (-n) b) : Z.Finite := by
  let A : Module.Dual ℂ W →ₗ[ℂ] (T → ℂ) :=
    { toFun φ b := φ (f b)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hmem (n : Z) : (fourier (-n.val) : T → ℂ) ∈ LinearMap.range A := by
    obtain ⟨φ, hφ⟩ := h n n.property
    exact ⟨φ, funext hφ⟩
  have hLI : LinearIndependent ℂ
      (fun n : Z ↦ (⟨(fourier (-n.val) : T → ℂ), hmem n⟩ : LinearMap.range A)) :=
    LinearIndependent.of_comp (LinearMap.range A).subtype
      (planeFourier_linearIndependent.comp (fun n : Z ↦ -n.val)
        (neg_injective.comp Subtype.coe_injective))
  have : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  have : Module.Finite ℂ (Module.Dual ℂ W) := (Module.finite_dual_iff ℂ).2 inferInstance
  have : Module.Finite ℂ (LinearMap.range A) := Module.Finite.range A
  exact Set.finite_coe_iff.mp hLI.finite_of_isNoetherian

/-- The additive-circle Fourier coefficients of any vector in a
finite-dimensional rotation-invariant subspace have finite support. -/
theorem finite_support_planeProjectiveFourierCoeff
    (W : Subrepresentation (planeProjectiveFunctionRepresentation.comp planeMatrixRotation))
    [Module.Finite ℂ W.toSubmodule] (f : W.toSubmodule) :
    (Function.support (fun n ↦ planeProjectiveFourierCoeff n f.val)).Finite := by
  let Z := {n : ℤ | n ≠ 0 ∧ planeProjectiveFourierCoeff n f.val ≠ 0}
  have hZ : Z.Finite := finite_of_fourier_dual_orbit
      (fun b ↦ W.toRepresentation (toCircle b) f) Z (by
        intro n hn
        let c := planeProjectiveFourierCoeff n f.val
        refine ⟨c⁻¹ • (planeProjectiveFourierCoeff n).comp W.toSubmodule.subtype, fun b ↦ ?_⟩
        change c⁻¹ * fourierCoeff (planeCirclePullback
          (planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle b)) f.val).val) n =
          fourier (-n) b
        rw [fourierCoeff_planeProjective_rotation _ _ _ hn.1]
        change c⁻¹ * (fourier (-n) b * c) = _
        rw [mul_comm (fourier (-n) b), ← mul_assoc, inv_mul_cancel₀ hn.2, one_mul])
  refine (hZ.union (Set.finite_singleton 0)).subset ?_
  intro n hn
  by_cases h : n = 0
  · exact Or.inr h
  · exact Or.inl ⟨h, hn⟩

/-- Away from the constant coefficient, the mode of index $m$ has
Fourier coefficient one at $2m$ and vanishes at every other index. -/
theorem planeProjectiveFourierCoeff_mode (m n : ℤ) (hn : n ≠ 0) :
    planeProjectiveFourierCoeff n (planeProjectiveMode m) = (Pi.single (2 * m) (1 : ℂ) : ℤ → ℂ) n := by
  change fourierCoeff (planeCirclePullback (planeProjectiveMode m).val) n = _
  have h : (⇑(planeCirclePullback (planeProjectiveMode m).val)) =
      (fourier (2 * m) : T → ℂ) + (fun _ ↦ -1) := by
    funext x
    simp only [planeCirclePullback_apply, planeProjectiveMode_apply, Pi.add_apply, fourier_apply,
      toCircle_zsmul, Circle.coe_zpow, sub_eq_add_neg]
  rw [h, fourierCoeff.add, Pi.add_apply, fourier_const _ _ hn, add_zero, fourierCoeff_fourier]
  · exact Continuous.integrable_of_hasCompactSupport (map_continuous _)
      (HasCompactSupport.of_compactSpace _)
  · exact continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The nonzero even modes are linearly independent. -/
theorem planeProjectiveMode_linearIndependent :
    LinearIndependent ℂ (fun m : {m : ℤ // m ≠ 0} ↦ planeProjectiveMode m.val) := by
  classical
  let I := {m : ℤ // m ≠ 0}
  let A : planeBasedEvenFunctions →ₗ[ℂ] (I → ℂ) :=
    { toFun f m := planeProjectiveFourierCoeff (2 * m.val) f
      map_add' f g := funext fun m ↦ map_add _ f g
      map_smul' c f := funext fun m ↦ map_smul _ c f }
  apply LinearIndependent.of_comp A
  have h (m : I) : A (planeProjectiveMode m.val) = Pi.single m (1 : ℂ) := by
    ext k
    rw [show A (planeProjectiveMode m.val) k =
      planeProjectiveFourierCoeff (2 * k.val) (planeProjectiveMode m.val) by rfl,
      planeProjectiveFourierCoeff_mode _ _ (mul_ne_zero (by decide) k.property)]
    by_cases e : k = m
    · subst k
      simp
    · have hne : 2 * k.val ≠ 2 * m.val := by
        intro h
        apply e
        apply Subtype.ext
        omega
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne e]
  have heq : (⇑A ∘ fun m : I ↦ planeProjectiveMode m.val) = fun m : I ↦ Pi.single m (1 : ℂ) :=
    funext h
  rw [heq]
  exact Pi.linearIndependent_single_one I ℂ


end ClassicalFPP.SectionFour.RealPlane

