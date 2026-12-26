import ClassicalFPP.SectionFiveQuaternionicStandardDetection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryOccurrence
import ClassicalFPP.SectionFiveQuaternionicOrdinaryNonzeroHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMultiplicityOne
import ClassicalFPP.PairIrreducibleSubquotientOfVector
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.IsotypicProjection
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture
import ClassicalFPP.SectionFiveQuaternionicNormalizedDeformationAction
import ClassicalFPP.OrdinaryCompactFixedFibreMaps
import ClassicalFPP.PositiveCompactHaarForm
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.SectionFiveQuaternionicRealPointSeparation
import ClassicalFPP.FiniteCoordinateHermitian
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.RationalCompactForms

/-! The positive compact reference form and the reality of the moving trace. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

section CompactEvaluationHaar

open Representation MeasureTheory
open scoped Manifold ContDiff

private local instance evaluationHaarRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance evaluationHaarScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Evaluation on compact translates constructs a positive reference form.
The original evaluation is the only map supplied: compact coinduction and
its Haar form are taken from the existing general theorems. -/
theorem exists_compactEvaluationHaarForm
    {E H K V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [BoundarylessManifold I K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (ev : V →ₗ[ℂ] Z) (hsep : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (b : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hpos : ∀ z ≠ 0, 0 < (b z z).re) :
    ∃ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      (∀ v w, B v w = ∫ k, b (ev (ρ k v)) (ev (ρ k w)) ∂μ) ∧
      B.IsSymm ∧ (∀ v ≠ 0, 0 < (B v v).re) ∧
      ∀ k v w, B (ρ k v) (ρ k w) = B v w := by
  let i : (⊥ : Subgroup K) →* K := (⊥ : Subgroup K).subtype
  let σ : Representation ℂ (⊥ : Subgroup K) Z := Representation.trivial ℂ _ _
  let f : Representation.IntertwiningMap (ρ.comp i) σ :=
    ⟨ev, fun c ↦ LinearMap.ext fun v ↦ by
      change ev (ρ (c : K) v) = ev v
      have hc : (c : K) = 1 := c.property
      simp only [hc, map_one, Module.End.one_apply]⟩
  let j₀ := (coinducedIntertwiningEquiv i ρ σ).symm f
  let T := smoothLocallyFinitePart I (coind i σ)
  let : AddCommGroup T.toSubmodule := Submodule.addCommGroup (R := ℂ) T.toSubmodule
  let j : ρ.IntertwiningMap T.toRepresentation :=
    ⟨j₀.toLinearMap.codRestrict T.toSubmodule
        (fun v ↦ map_mem_smoothLocallyFinitePart j₀ (hρ v)),
      fun k ↦ LinearMap.ext fun v ↦
        Subtype.ext (j₀.isIntertwining ρ (coind i σ) k v)⟩
  have he (v : V) (k : K) : (j v).val.val k = ev (ρ k v) := rfl
  have hj (v : V) (hv : v ≠ 0) : j v ≠ 0 := by
    intro hz
    apply hv
    apply hsep
    intro k
    have h := congrArg (fun w : T.toSubmodule ↦ w.val.val k) hz
    change ev (ρ k v) = 0 at h
    exact h
  obtain ⟨H₀, hH₀, hs₀, hK₀⟩ :=
    exists_compactInductionHaarHermitianForm (IK := I) i σ μ b hb
  have hp₀ := ClassicalFPP.NormalizedParabolic.compactHaarForm_positive i σ μ b hpos H₀ hH₀
  let B := (H₀.comp j.toLinearMap).compl₂ j.toLinearMap
  refine ⟨B, ?_, ⟨fun v w ↦ hs₀.eq (j v) (j w)⟩, ?_, ?_⟩
  · intro v w
    change H₀ (j v) (j w) = _
    rw [hH₀]
    simp only [he]
  · intro v hv
    exact hp₀ (j v) (hj v hv)
  · intro k v w
    change H₀ (j (ρ k v)) (j (ρ k w)) = H₀ (j v) (j w)
    rw [j.isIntertwining ρ T.toRepresentation k v,
      j.isIntertwining ρ T.toRepresentation k w]
    exact hK₀ k (j v) (j w)

end CompactEvaluationHaar

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

private theorem trace_pair_star_of_signature
    {J : Type*} [Fintype J] [DecidableEq J]
    (H X Y : Matrix J J ℂ) (hH : H * H = 1)
    (hX : star X * H + H * X = 0) (hY : star Y * H + H * Y = 0) :
    star (Matrix.trace (X * Y)) = Matrix.trace (X * Y) := by
  have hs (Z : Matrix J J ℂ) (hZ : star Z * H + H * Z = 0) :
      star Z = -(H * Z * H) := by
    have hz : star Z * H = -(H * Z) := by
      apply sub_eq_zero.mp
      simpa only [sub_neg_eq_add] using hZ
    simpa only [Matrix.mul_assoc, hH, Matrix.mul_one, Matrix.neg_mul] using
      congrArg (fun M : Matrix J J ℂ ↦ M * H) hz
  calc
    star (Matrix.trace (X * Y)) = Matrix.trace (star (X * Y)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    _ = Matrix.trace ((H * Y * H) * (H * X * H)) := by
      rw [star_mul, hs Y hY, hs X hX, neg_mul_neg]
    _ = Matrix.trace (H * (Y * X) * H) := by
      congr 1
      calc
        (H * Y * H) * (H * X * H) = H * Y * (H * H) * X * H := by
          simp only [Matrix.mul_assoc]
        _ = H * (Y * X) * H := by rw [hH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace ((Y * X) * (H * H)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm H, Matrix.mul_assoc]
    _ = Matrix.trace (X * Y) := by rw [hH, Matrix.mul_one, Matrix.trace_mul_comm]

/-- The actual moving functional is real on the original real Lie algebra.
Its established split-trace description reduces this to the signature
relations of the two original real matrices. -/
theorem quaternionicMovingBlockTrace_star_real (s m : ℕ) (I : Finset (Fin s))
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :
    star (quaternionicMovingBlockTrace m I ((1 : ℂ) ⊗ₜ[ℝ] Y)) =
      quaternionicMovingBlockTrace m I ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
  let ε := signaturePlaneSign (Fin (s + m)) (Fin s)
  let S := quaternionicResidualSplitElement s m (quaternionicMovingLineParameters I)
  let H := (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)
  have hS : star S.val.val * H + H * S.val.val = 0 :=
    (quaternionicSymplecticRealLie_mem ε S.val).mp S.property
  have hY : star Y.val.val * H + H * Y.val.val = 0 :=
    (quaternionicSymplecticRealLie_mem ε Y.val).mp Y.property
  have he : ((quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _))
      ((1 : ℂ) ⊗ₜ[ℝ] Y)).val = Y.val.val := by
    change (quaternionicSymplecticComplexificationMap ε ((1 : ℂ) ⊗ₜ[ℝ] Y)).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  rw [quaternionicMovingBlockTrace_eq_splitTrace, quaternionicSplitTraceDirection_apply, he]
  change star ((1 / 2 : ℂ) * Matrix.trace (S.val.val * Y.val.val)) = _
  rw [star_mul', trace_pair_star_of_signature H S.val.val Y.val.val
    (quaternionicSignatureForm_square ε (signaturePlaneSign_square _ _)) hS hY]
  norm_num [S]

end ClassicalFPP.SectionFive
