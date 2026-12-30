import SharedGK.Modules.Basic
import ClassicalFPP.SplitSymplecticEndTransition
import ClassicalFPP.CoinducedSections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The prescribed symplectic-end source in the actual unitary coinduced representation. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

section Source

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual unitary determinant character to the power `A`. -/
def endCompactDeterminantCharacter (A : ℕ) : Matrix.unitaryGroup I ℂ →* ℂ where
  toFun g := g.val.det ^ A
  map_one' := by simp
  map_mul' g h := by simp only [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, mul_pow]

/-- On the unitary group, entrywise conjugation is the dual defining representation. -/
def endCompactDualRepresentation : Representation ℂ (Matrix.unitaryGroup I ℂ) (I → ℂ) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom.comp ((starRingEnd ℂ).mapMatrix).toMonoidHom).comp
    (Matrix.unitaryGroup I ℂ).subtype

theorem endCompactDualRepresentation_matrix (g : Matrix.unitaryGroup I ℂ) :
    g.val.map (starRingEnd ℂ) = ((Unitary.toUnits g)⁻¹).val.transpose := by
  ext i j
  rfl

/-- The prescribed compact source `det^A` tensored with the dual defining representation. -/
def endCompactSourceRepresentation (A : ℕ) :
    Representation ℂ (Matrix.unitaryGroup I ℂ) (I → ℂ) :=
  scalarCharacterTwist (endCompactDeterminantCharacter A).toHomUnits endCompactDualRepresentation

/-- The prescribed compact target `det^A` tensored with the defining representation. -/
def endCompactTargetRepresentation (A : ℕ) :
    Representation ℂ (Matrix.unitaryGroup I ℂ) (I → ℂ) :=
  scalarCharacterTwist (endCompactDeterminantCharacter A).toHomUnits
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.unitaryGroup I ℂ).subtype)

theorem endCompactSourceRepresentation_apply (A : ℕ) (g : Matrix.unitaryGroup I ℂ) (w : I → ℂ) :
    endCompactSourceRepresentation A g w = g.val.det ^ A • (g.val.map (starRingEnd ℂ)) *ᵥ w := rfl

theorem endCompactTargetRepresentation_apply (A : ℕ) (g : Matrix.unitaryGroup I ℂ) (w : I → ℂ) :
    endCompactTargetRepresentation A g w = g.val.det ^ A • (g.val *ᵥ w) := rfl

end Source

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev endCompactIntersectionProduct (J : Type*) [Fintype J] [DecidableEq J] :=
  unitary ℝ × Matrix.unitaryGroup J ℂ

local notation "K" => Matrix.unitaryGroup (Unit ⊕ J) ℂ
local notation "C" => endCompactIntersectionProduct J
local notation "a₀" => (Sum.inl () : Unit ⊕ J)

/-- The actual embedding `(epsilon,B) |-> diag(epsilon,B)` into the unitary group. -/
def endCompactIntersectionInclusion : C →* K where
  toFun c :=
    ⟨Matrix.fromBlocks (fun _ _ : Unit ↦ ((c.1.val : ℝ) : ℂ)) 0 0 c.2.val, by
      have hc : ((c.1.val : ℝ) : ℂ) * ((c.1.val : ℝ) : ℂ) = 1 := by
        exact_mod_cast (by simpa using c.1.property.1 : c.1.val * c.1.val = 1)
      have hB₁ : c.2.val.conjTranspose * c.2.val = 1 := c.2.property.1
      have hB₂ : c.2.val * c.2.val.conjTranspose = 1 := c.2.property.2
      constructor
      all_goals
        simp only [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
          Matrix.fromBlocks_multiply, Matrix.conjTranspose_zero, Matrix.zero_mul,
          Matrix.mul_zero, add_zero, zero_add, hB₁, hB₂]
        ext i j
        cases i <;> cases j
        all_goals simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hc, Matrix.one_apply]
    ⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  map_mul' c d := by
    apply Subtype.ext
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.mul_apply, Complex.ofReal_mul]

theorem endCompactIntersectionInclusion_det (c : C) :
    (endCompactIntersectionInclusion c).val.det = ((c.1.val : ℝ) : ℂ) * c.2.val.det := by
  change (Matrix.fromBlocks (fun _ _ : Unit ↦ ((c.1.val : ℝ) : ℂ)) 0 0 c.2.val).det = _
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]

theorem endCompactIntersectionInclusion_injective :
    Function.Injective (endCompactIntersectionInclusion (J := J)) := by
  intro c d hcd
  apply Prod.ext
  · apply Subtype.ext
    have he := congrArg (fun g : K ↦ g.val a₀ a₀) hcd
    exact Complex.ofReal_injective he
  · apply Subtype.ext
    exact congrArg (fun g : K ↦ g.val.toBlocks₂₂) hcd

theorem endCompactSourceRepresentation_active (n : ℕ) (c : C) (w : (Unit ⊕ J) → ℂ) :
    endCompactSourceRepresentation (n + 1) (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀ := by
  have hc : ((c.1.val : ℝ) : ℂ) * ((c.1.val : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by simpa using c.1.property.1 : c.1.val * c.1.val = 1)
  rw [endCompactSourceRepresentation_apply, endCompactIntersectionInclusion_det]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_unique]
  change ((((c.1.val : ℝ) : ℂ) * c.2.val.det) ^ (n + 1)) *
    (star (((c.1.val : ℝ) : ℂ)) * w a₀ + ∑ j : J, star (0 : ℂ) * w (Sum.inr j)) = _
  simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
  rw [mul_pow, pow_succ]
  calc
    _ = (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) *
        ((((c.1.val : ℝ) : ℂ) * ((c.1.val : ℝ) : ℂ)) * w a₀) := by ring
    _ = _ := by rw [hc, one_mul]

theorem endCompactTargetRepresentation_active (n : ℕ) (c : C) (w : (Unit ⊕ J) → ℂ) :
    endCompactTargetRepresentation (n + 1) (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀ := by
  have hc : ((c.1.val : ℝ) : ℂ) * ((c.1.val : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by simpa using c.1.property.1 : c.1.val * c.1.val = 1)
  rw [endCompactTargetRepresentation_apply, endCompactIntersectionInclusion_det]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_unique]
  change ((((c.1.val : ℝ) : ℂ) * c.2.val.det) ^ (n + 1)) *
    (((c.1.val : ℝ) : ℂ) * w a₀ + ∑ j : J, (0 : ℂ) * w (Sum.inr j)) = _
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [mul_pow, pow_succ]
  calc
    _ = (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) *
        ((((c.1.val : ℝ) : ℂ) * ((c.1.val : ℝ) : ℂ)) * w a₀) := by ring
    _ = _ := by rw [hc, one_mul]

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The original sign character on the real line, tensored with the complementary compact action. -/
def endCompactFibreRepresentation (n : ℕ) (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H) :
    Representation ℂ C H :=
  let χ : C →* ℂ :=
    { toFun := fun c ↦ ((c.1.val : ℝ) : ℂ) ^ n
      map_one' := by simp
      map_mul' := by
        intro c d
        simp [mul_pow] }
  scalarCharacterTwist χ.toHomUnits (ρ.comp (MonoidHom.snd _ _))

/-- The prescribed evaluation is an actual intertwiner on the compact inducing intersection. -/
def endCompactFibreMap (n : ℕ)
    (τ : Representation ℂ K ((Unit ⊕ J) → ℂ))
    (hτ : ∀ c w, τ (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    Representation.IntertwiningMap
      (τ.comp endCompactIntersectionInclusion)
      (endCompactFibreRepresentation n ρ) :=
  (endSourceEvaluation a₀ h).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro c w
    change (τ (endCompactIntersectionInclusion c) w a₀) • h =
      ((c.1.val : ℝ) : ℂ) ^ n • ρ c.2 (w a₀ • h)
    rw [hτ, map_smul, hlow, smul_smul, smul_smul]
    congr 1
    ring)

/-- Frobenius reciprocity constructs the prescribed compact source map.
Its identity evaluation is exactly `w(active) * h`. -/
theorem exists_endCompactOccurrence_of_active (n : ℕ)
    (τ : Representation ℂ K ((Unit ⊕ J) → ℂ))
    (hτ : ∀ c w, τ (endCompactIntersectionInclusion c) w a₀ =
      (((c.1.val : ℝ) : ℂ) ^ n * c.2.val.det ^ (n + 1)) * w a₀)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    ∃ T : τ.IntertwiningMap
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)),
      T ≠ 0 ∧ ∀ w, (T w).val 1 = w a₀ • h := by
  let φ := endCompactFibreMap n τ hτ ρ h hlow
  let T := (coinducedIntertwiningEquiv endCompactIntersectionInclusion
    τ
    (endCompactFibreRepresentation n ρ)).symm φ
  have hT (w : (Unit ⊕ J) → ℂ) : (T w).val 1 = w a₀ • h := by
    have he := CompactSections.leftSection_lift endCompactIntersectionInclusion
      τ
      (endCompactFibreRepresentation n ρ) φ w 1
    change (T w).val (1 : K)⁻¹ =
      φ (τ (1 : K)⁻¹ w) at he
    rw [inv_one, map_one, Module.End.one_apply] at he
    exact he
  refine ⟨T, ?_, hT⟩
  intro hz
  have he := hT (Pi.single a₀ 1)
  rw [hz] at he
  exact hh (by simpa using he.symm)

/-- The prescribed source occurs in the actual unitary coinduced representation. -/
theorem exists_endCompactSourceOccurrence (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    ∃ T : (endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)),
      T ≠ 0 ∧ ∀ w, (T w).val 1 = w a₀ • h :=
  exists_endCompactOccurrence_of_active n (endCompactSourceRepresentation (n + 1))
    (endCompactSourceRepresentation_active n) ρ h hh hlow

/-- The prescribed target occurs in the same actual unitary coinduced representation. -/
theorem exists_endCompactTargetOccurrence (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0) (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h) :
    ∃ T : (endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)),
      T ≠ 0 ∧ ∀ w, (T w).val 1 = w a₀ • h :=
  exists_endCompactOccurrence_of_active n (endCompactTargetRepresentation (n + 1))
    (endCompactTargetRepresentation_active n) ρ h hh hlow

end ClassicalFPP.SplitSymplecticEnd
