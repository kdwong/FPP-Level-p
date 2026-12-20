import ClassicalFPP.SectionFourMovingBlockDeterminant
import ClassicalFPP.SectionFourMovingBlockDirection
import ClassicalFPP.ParabolicParameterCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential

/-! The moving character on real one-parameter subgroups and its
comparison with the parameter in the prescribed ordinary induction. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

section Exponential

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "Sp" => Matrix.symplecticGroup (Fin r) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Mat" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ
local notation "C" => centralRealCartanChange s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "w" x => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x

private theorem centralMixed_exp (X : Mat) (t : ℝ) :
    ((C)⁻¹).val * NormedSpace.exp (t • X) * (C).val =
      NormedSpace.exp (t • (((C)⁻¹).val * X * (C).val)) := by
  let U : Matˣ :=
    ⟨(C).val, ((C)⁻¹).val, congrArg Subtype.val (mul_inv_cancel (C)),
      congrArg Subtype.val (inv_mul_cancel (C))⟩
  calc
    _ = NormedSpace.exp (((C)⁻¹).val * (t • X) * (C).val) :=
      (Matrix.exp_units_conj' U (t • X)).symm
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Every real vector preserving the split flag yields an exponential
one-parameter subgroup in the corresponding original real parabolic. -/
theorem exists_centralRealSplitFlagExponential (x : Fin r → ℝ) (X : sp)
    (hX : (((C)⁻¹).val * X.val * (C).val).BlockTriangular (fun i ↦ -(w x) i)) :
    ∃ a : Multiplicative ℝ →* centralRealSplitFlagParabolic hs x,
      ∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val) := by
  obtain ⟨a, _, ha⟩ := exists_symplectic_exponentialHom X.val X.property
  refine ⟨a.codRestrict _ ?_, ha⟩
  intro t
  rw [centralRealSplitFlagParabolic_mem,
    show (a t).val = NormedSpace.exp (t.toAdd • X.val) from ha t.toAdd,
    centralMixed_exp hs]
  apply Matrix.BlockTriangular.exp
  intro i j hij
  rw [Matrix.smul_apply, hX hij, smul_zero]

/-- The scalar twist of parameter $v$ on the real moving parabolic. -/
def centralMovingTwist (E : Finset Line) (v : ℂ) :
    centralMovingLineParabolicGroup hs E →* ℂˣ :=
  NormalizedParabolic.parameterCharacter (centralMovingLogAbsDet hs E)
    (v • Complex.ofRealCLM.toLinearMap)

theorem centralMovingTwist_eq_one_of_orthogonal (E : Finset Line) (v : ℂ)
    (a : centralMovingLineParabolicGroup hs E) (ha : a.val.valᵀ * a.val.val = 1) :
    centralMovingTwist hs E v a = 1 := by
  apply Units.ext
  rw [centralMovingTwist, NormalizedParabolic.parameterCharacter_apply,
    centralMovingLogAbsDet_eq_zero_of_orthogonal hs E a ha, map_zero, Complex.exp_zero]
  rfl

/-- The exponential moving twist has derivative $v$ times the sum of the
moving split coordinates on every real one-parameter subgroup. -/
theorem centralMovingTwist_hasDerivAt_exponential
    (E : Finset Line) (v : ℂ) (X : sp)
    (a : Multiplicative ℝ →* centralMovingLineParabolicGroup hs E)
    (ha : ∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val)) :
    HasDerivAt (fun t : ℝ ↦ (centralMovingTwist hs E v (a (Multiplicative.ofAdd t)) : ℂ))
      (v * ∑ q ∈ E, (((C)⁻¹).val * X.val * (C).val)
        (.inl (signOrdinaryLineAxis s hs q)) (.inl (signOrdinaryLineAxis s hs q))) 0 := by
  let A : Mat := ((C)⁻¹).val * X.val * (C).val
  let g : ℝ → centralMovingLineParabolicGroup hs E := fun t ↦ a (Multiplicative.ofAdd t)
  have h0 : g 0 = 1 := map_one a
  have hcurve : HasDerivAt (fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val) A 0 := by
    have he : (fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val) =
        fun t : ℝ ↦ NormedSpace.exp (t • A) := by
      funext t
      rw [show (g t).val.val = _ from ha t, centralMixed_exp hs]
    rw [he]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hlog : HasDerivAt (fun t ↦ (centralMovingLogAbsDet hs E (g t)).toAdd)
      (∑ q ∈ E, A (.inl (signOrdinaryLineAxis s hs q))
        (.inl (signOrdinaryLineAxis s hs q))) 0 := by
    simpa only [centralMovingPositiveRestriction_trace] using
      centralMovingLogAbsDet_hasDerivAt_curve hs E g A h0 hcurve
  let l : ℝ → ℝ := fun t ↦ (centralMovingLogAbsDet hs E (g t)).toAdd
  have hl0 : l 0 = 0 := by
    change (centralMovingLogAbsDet hs E (g 0)).toAdd = 0
    rw [h0, map_one]
    rfl
  have hl := hlog.ofReal_comp.const_mul v
  change HasDerivAt (fun t ↦ v * (l t : ℂ))
    (v * ↑(∑ q ∈ E, A (.inl (signOrdinaryLineAxis s hs q))
      (.inl (signOrdinaryLineAxis s hs q)))) 0 at hl
  have ht := hl.cexp
  rw [hl0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at ht
  exact ht

end Exponential

section OrdinaryInduction

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "C" => centralRealCartanChange s hs

/-- On an ordinary real parabolic exponential in the moving group, the
derivative of the determinant twist is the change in the algebraic
inducing differential of the chosen datum. -/
theorem centralMovingTwist_matches_ordinaryDifferential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (E : Finset Line) (v : ℂ) (X : sp)
    (hX : (1 : ℂ) ⊗ₜ[ℝ] X ∈ J.data.outer.parabolicData.parabolic)
    (a : Multiplicative ℝ →* centralMovingLineParabolicGroup hs E)
    (ha : ∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val)) :
    let Y : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] X, hX⟩
    let ν' := ν + v • centralMovingLineDirection hs hpos η hη hlen hform E
    HasDerivAt (fun t : ℝ ↦ (centralMovingTwist hs E v (a (Multiplicative.ofAdd t)) : ℂ))
      ((J.data.outerSplit.character ν').differential Y -
        (J.data.outerSplit.character ν).differential Y) 0 := by
  dsimp only
  rw [centralMovingLineDirection_differential hs hpos η hη hlen hform, add_sub_cancel_left]
  have hmat :
      (centralRealSplitCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] X)).val =
        (((C)⁻¹).val * X.val * (C).val).map (algebraMap ℝ ℂ) := by
    rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
    change ((C)⁻¹).val.map (algebraMap ℝ ℂ) * X.val.map (algebraMap ℝ ℂ) *
      (C).val.map (algebraMap ℝ ℂ) = _
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  change HasDerivAt _ (v * ∑ q ∈ E,
    (centralRealSplitCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] X)).val
      (.inl (signOrdinaryLineAxis s hs q)) (.inl (signOrdinaryLineAxis s hs q))) 0
  rw [hmat]
  simp only [Matrix.map_apply, ← map_sum]
  exact centralMovingTwist_hasDerivAt_exponential hs E v X a ha

end OrdinaryInduction

end ClassicalFPP.SectionFour

