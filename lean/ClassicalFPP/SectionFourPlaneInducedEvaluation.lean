import ClassicalFPP.SectionFourPlaneCompactTransition

/-! The real-plane coefficient for the normalized induced Lie action.

The evaluation identities below are deduced from the parabolic action
and compact equivariance. They are not assumed identities for the
projected action on the target component.
-/

noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

def planeCartanParabolic : planeParabolic :=
  ⟨cartanH.val, by rw [cartanH_matrix]; constructor <;> rfl⟩

variable {W D S : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  [AddCommGroup S] [Module ℂ S]

theorem normalizedPlaneInducingAction_cartan (x t : ℂ) (d : D) :
    normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t
      planeCartanParabolic d = (2 : ℂ) • ⁅planeH, d⁆ := by
  have hb : planeTracelessProjection (planeBlock planeCartanParabolic) = (2 : ℂ) • planeH := by
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [planeTracelessProjection, planeBlock, planeCartanParabolic,
        cartanH_matrix, planeH, Matrix.submatrix]
  change ⁅planeTracelessProjection (planeBlock planeCartanParabolic), d⁆ +
    (t * planeDeterminantCharacter planeCartanParabolic + x * planeLine planeCartanParabolic +
      parabolicHalfTrace planeNilradicalAdjoint planeCartanParabolic) • d = _
  have hχ : planeDeterminantCharacter planeCartanParabolic = 0 ∧
      planeLine planeCartanParabolic = 0 ∧
      parabolicHalfTrace planeNilradicalAdjoint planeCartanParabolic = 0 := by
    constructor
    · simp [planeDeterminantCharacter, planeCartanParabolic, cartanH_matrix]
    constructor
    · simp [planeLine, planeCartanParabolic, cartanH_matrix]
    change (1 / 2 : ℂ) * LinearMap.trace ℂ (Fin 2 → ℂ)
      (nilradicalAction planeCartanParabolic.val) = 0
    rw [nilradicalAction_trace]
    simp [planeCartanParabolic, cartanH_matrix]
  rw [hb, smul_lie, hχ.1, hχ.2.1, hχ.2.2]
  simp

/-- The Cartan evaluation identity follows from the original parabolic
action and the equivariance of the source compact type. -/
theorem planeInducedEvaluation_cartan
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D) (T : W →ₗ[ℂ] S) (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (s : S),
      ε (Γ Y.val s) = normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε s))
    (hK : ∀ (X : compactLie) (w : W), Γ X.val (T w) = T ⁅X, w⁆) :
    IsPlaneCartanEvaluation (ε.comp T) := by
  intro w
  change ε (T ⁅cartanH, w⁆) = _
  rw [← hK]
  change ε (Γ planeCartanParabolic.val (T w)) = _
  rw [hP, normalizedPlaneInducingAction_cartan]
  rfl

/-- The ambient Lie action applied to the source compact type. -/
def planeInducedTensorAction (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (T : W →ₗ[ℂ] S) :
    symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] S :=
  planeTensorSectionAction (Γ.toLinearMap.comp symmetricTracefree.subtype) T

omit [LieRingModule compactLie W] [LieModule ℂ compactLie W] in
@[simp] theorem planeInducedTensorAction_tmul
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (T : W →ₗ[ℂ] S)
    (Y : symmetricTracefree) (w : W) :
    planeInducedTensorAction Γ T (Y ⊗ₜ[ℂ] w) = Γ Y.val (T w) := rfl

theorem planeParabolicPart_sub_compactTangent (Y : symmetricTracefree) :
    (planeParabolicPart Y).val - (compactTangent Y).val = Y.val := by
  change Y.val + compactPart Y.val - compactPart Y.val = Y.val
  abel

theorem oppositePlaneParabolicPart_add_compactTangent (Y : symmetricTracefree) :
    (oppositePlaneParabolicPart Y).val + (compactTangent Y).val = Y.val := by
  change Y.val - compactPart Y.val + compactPart Y.val = Y.val
  abel

/-- The compact-picture derivative for the original normalized parabolic
action, deduced from the two restrictions of the ambient Lie action. -/
theorem planeInducedTensorAction_evaluation
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D) (T : W →ₗ[ℂ] S) (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (s : S),
      ε (Γ Y.val s) = normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε s))
    (hK : ∀ (X : compactLie) (w : W), Γ X.val (T w) = T ⁅X, w⁆) :
    ε.comp (planeInducedTensorAction Γ T) = fullPlaneInducingEvaluation (ε.comp T) x t := by
  apply TensorProduct.ext'
  intro Y w
  change ε (Γ Y.val (T w)) = fullPlaneInducingEvaluation (ε.comp T) x t (Y ⊗ₜ[ℂ] w)
  rw [fullPlaneInducingEvaluation_tmul,
    ← planeParabolicPart_sub_compactTangent Y, map_sub, LinearMap.sub_apply,
    map_sub, hP, hK]
  rfl

/-- The opposite parabolic gives the opposite compact differential and
half-trace on the same source compact type. -/
theorem oppositePlaneInducedTensorAction_evaluation
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D) (T : W →ₗ[ℂ] S) (x t : ℂ)
    (hP : ∀ (Y : oppositePlaneParabolic) (s : S),
      ε (Γ Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε s))
    (hK : ∀ (X : compactLie) (w : W), Γ X.val (T w) = T ⁅X, w⁆) :
    ε.comp (planeInducedTensorAction Γ T) = oppositePlaneInducingEvaluation (ε.comp T) x t := by
  apply TensorProduct.ext'
  intro Y w
  change ε (Γ Y.val (T w)) = oppositePlaneInducingEvaluation (ε.comp T) x t (Y ⊗ₜ[ℂ] w)
  rw [oppositePlaneInducingEvaluation_tmul,
    ← oppositePlaneParabolicPart_add_compactTangent Y, map_add, LinearMap.add_apply,
    map_add, hP, hK]
  simp only [neg_lie, map_neg, sub_neg_eq_add]
  rfl

variable [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

/-- The real-plane coefficient on the actual ambient action of the target
generated by its highest vector. The derived plane term is proved to vanish. -/
theorem planeInducedAction_on_target
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D) (T : W →ₗ[ℂ] S) (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (s : S),
      ε (Γ Y.val s) = normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε s))
    (hK : ∀ (X : compactLie) (w : W), Γ X.val (T w) = T ⁅X, w⁆)
    (k : ℕ) (hk : 0 < k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : ε (T v) ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) :
    (ε.comp (planeInducedTensorAction Γ T)).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t + ((k : ℂ) + 1) / 2) •
        (detectionEvaluation (ε.comp T)).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap := by
  rw [planeInducedTensorAction_evaluation Γ ε T x t hP hK]
  exact fullPlaneInducingEvaluation_on_target (ε.comp T)
    (planeInducedEvaluation_cartan Γ ε T x t hP hK) k hk v P hv vp vm Pp Pm hgen x t

theorem oppositePlaneInducedAction_on_target
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D) (T : W →ₗ[ℂ] S) (x t : ℂ)
    (hP : ∀ (Y : oppositePlaneParabolic) (s : S),
      ε (Γ Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε s))
    (hK : ∀ (X : compactLie) (w : W), Γ X.val (T w) = T ⁅X, w⁆)
    (hφ : IsPlaneCartanEvaluation (ε.comp T)) (k : ℕ) (hk : 0 < k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : ε (T v) ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) :
    (ε.comp (planeInducedTensorAction Γ T)).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t - ((k : ℂ) + 1) / 2) •
        (detectionEvaluation (ε.comp T)).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap := by
  rw [oppositePlaneInducedTensorAction_evaluation Γ ε T x t hP hK]
  exact oppositePlaneInducingEvaluation_on_target (ε.comp T) hφ k hk v P hv vp vm Pp Pm hgen x t

end ClassicalFPP.SectionFour.RealPlane
