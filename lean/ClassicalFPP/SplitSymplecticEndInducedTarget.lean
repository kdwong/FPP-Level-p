import SharedGK.Modules.Basic
import ClassicalFPP.SplitSymplecticEndLieCovariance
import ClassicalFPP.SplitSymplecticEndNormalizedScalar
import ClassicalFPP.CoinducedSubEvaluation

/-! Identification of the raised target in compact coinduction by its identity evaluation. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I C H : Type*} [Fintype I] [LinearOrder I] [Group C]
  [AddCommGroup H] [Module ℂ H]

/-- Evaluation at the identity of a compactly coinduced section. -/
def endSectionEvaluation
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) : S.toSubmodule →ₗ[ℂ] H where
  toFun s := s.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private local instance endSubmoduleAddCommGroup
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The raised symplectic target equals the source-normalized target
intertwiner once their values at the identity agree. -/
theorem endTargetAmbientAction_eq_normalized_target
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ))
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
    (T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation)
    (j : (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation)
    (x : ℂ) (h : H)
    (hP : ∀ (Y : endLineStabilizer i) (s : S.toSubmodule),
      endSectionEvaluation ι ρ S (Γ ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ x Y (endSectionEvaluation ι ρ S s))
    (hK : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hΓ : ∀ g B s,
      S.toRepresentation g (Γ (upperRightSymmetricLieMap B) s) =
        Γ (upperRightSymmetricLieMap
          (ClassicalFPP.SectionFour.symmetricCongruence g.val B))
          (S.toRepresentation g s))
    (hT : (endSectionEvaluation ι ρ S).comp T.toLinearMap =
      endSourceEvaluation i h)
    (hj : (endSectionEvaluation ι ρ S).comp j.toLinearMap =
      endSourceEvaluation i h)
    (v : I → ℂ) :
    endTargetAmbientAction Γ T.toLinearMap v =
      (x + (Fintype.card I : ℂ)) • j v := by
  let F := endTargetAmbientIntertwiningMap (Fintype.card I)
    S.toRepresentation Γ T.toLinearMap
    (fun g w => (Representation.IntertwiningMap.isIntertwining _ _ T g w).symm) hΓ
  have hF (w : I → ℂ) :
      (F w).val.val 1 =
        (x + (Fintype.card I : ℂ)) • (j w).val.val 1 := by
    have he := symplectic_end_transition i σ Γ
      (endSectionEvaluation ι ρ S) T.toLinearMap x h hP hK hT w
    have hjw := LinearMap.congr_fun hj w
    change (endSectionEvaluation ι ρ S) (j w) = w i • h at hjw
    change (endSectionEvaluation ι ρ S) (F w) =
      (x + (Fintype.card I : ℂ)) •
        (endSectionEvaluation ι ρ S) (j w)
    rw [endTargetAmbientIntertwiningMap_apply, he, hjw, smul_smul]
  have hEq := ClassicalFPP.CompactSections.subCoinduced_intertwiner_eq_smul_of_evaluation
    ι ρ S (endCompactTargetRepresentation (Fintype.card I))
    F j (x + (Fintype.card I : ℂ)) hF
  have hv := congrArg (fun K :
      (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
        S.toRepresentation => K v) hEq
  rw [endTargetAmbientIntertwiningMap_apply] at hv
  simpa only [Representation.IntertwiningMap.smul_apply] using hv

/-- The symplectic end scalar follows in actual compact coinduction from
parabolic evaluation, compact covariance, and the normalized intertwining
identity, without assuming the raised-target coefficient. -/
theorem endTargetScalar_in_coinduction
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ))
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γplus Γminus :
      LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
    (T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation)
    (j : (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation)
    (x : ℂ) (h : H) (hh : h ≠ 0)
    (hPplus : ∀ (Y : endLineStabilizer i) (s : S.toSubmodule),
      endSectionEvaluation ι ρ S (Γplus ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ x Y (endSectionEvaluation ι ρ S s))
    (hPminus : ∀ (Y : endLineStabilizer i) (s : S.toSubmodule),
      endSectionEvaluation ι ρ S (Γminus ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ (-x) Y (endSectionEvaluation ι ρ S s))
    (hKplus : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γplus ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hKminus : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γminus ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hΓplus : ∀ g B s,
      S.toRepresentation g (Γplus (upperRightSymmetricLieMap B) s) =
        Γplus (upperRightSymmetricLieMap
          (ClassicalFPP.SectionFour.symmetricCongruence g.val B))
          (S.toRepresentation g s))
    (hT : (endSectionEvaluation ι ρ S).comp T.toLinearMap =
      endSourceEvaluation i h)
    (hj : (endSectionEvaluation ι ρ S).comp j.toLinearMap =
      endSourceEvaluation i h)
    (A : S.toSubmodule →ₗ[ℂ] S.toSubmodule) (a : ℂ)
    (hinter : ∀ v, A (endTargetAmbientAction Γplus T.toLinearMap v) =
      -endTargetAmbientAction Γminus T.toLinearMap v)
    (hAj : A.comp j.toLinearMap = a • j.toLinearMap)
    (hden : x + (Fintype.card I : ℂ) ≠ 0) :
    a = (x - (Fintype.card I : ℂ)) /
      (x + (Fintype.card I : ℂ)) := by
  have hraise (v : I → ℂ) :
      endTargetAmbientAction Γplus T.toLinearMap v =
        (x + (Fintype.card I : ℂ)) • j v :=
    endTargetAmbientAction_eq_normalized_target ι ρ S i σ Γplus
      T j x h hPplus hKplus hΓplus hT hj v
  exact symplectic_end_normalized_scalar_of_intertwining
    i σ Γplus Γminus (endSectionEvaluation ι ρ S)
    T.toLinearMap j.toLinearMap x h hh hPminus hKminus hT hj
    hraise A a hinter hAj hden

end ClassicalFPP.SplitSymplecticEnd
