import ClassicalFPP.SectionFourPlaneInducedTransition
import ClassicalFPP.SectionFourPlaneTargetRepresentation

/-! The real-plane exchange for original special orthogonal compact types.

The compact Lie action is the actual complexified orbit differential.
The target group action is constructed on its highest-weight submodule.
Thus neither a differential comparison nor compact invariance of that
submodule is a premise of the transition theorem.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct SpecialOrthogonalCayley Matrix.Norms.Operator

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance originalReal (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U

private local instance originalTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)

/-- The original complexified orbit differential in the fixed orthogonal
matrix coordinates. -/
def planeCompactDifferential : compactLie →ₗ⁅ℂ⁆ Module.End ℂ W :=
  (complexifiedFiniteRepresentationLieHom inferInstance τ hτ).comp planeCompactLieEquiv.symm.toLieHom

theorem planeCompactDifferential_real
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W) :
    finiteRepresentationDifferential inferInstance τ hτ X w =
      planeCompactDifferential τ hτ (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X)) w := by
  change finiteRepresentationDifferential inferInstance τ hτ X w =
    complexifiedFiniteRepresentationLieHom inferInstance τ hτ
      (planeCompactLieEquiv.symm (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X))) w
  rw [planeCompactLieEquiv.symm_apply_apply,
    complexifiedFiniteRepresentationLieHom_apply,
    complexifiedFiniteRepresentationDifferential_tmul, one_smul]

variable [Representation.IsIrreducible τ]

theorem planeCompactDifferential_irreducible :
    letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential τ hτ)
    LieModule.IsIrreducible ℂ compactLie W := by
  letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential τ hτ)
  letI : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ planeCompactGroup) τ.asModule
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hND (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W) (hw : w ∈ N) :
      finiteRepresentationDifferential inferInstance τ hτ X w ∈ N := by
    have hm := N.lie_mem (x := planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X)) hw
    change planeCompactDifferential τ hτ (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X)) w ∈ N at hm
    rw [← planeCompactDifferential_real] at hm
    exact hm
  let Q : Subrepresentation τ :=
    ⟨N.toSubmodule, submodule_invariant_of_finiteRepresentationDifferential
      inferInstance τ hτ N.toSubmodule hND⟩
  rcases eq_bot_or_eq_top Q with hQ | hQ
  · have he : N = ⊥ := by
      apply LieSubmodule.toSubmodule_injective
      exact congrArg Subrepresentation.toSubmodule hQ
    exact (hN he).elim
  · apply LieSubmodule.toSubmodule_injective
    exact congrArg Subrepresentation.toSubmodule hQ

variable {C D : Type*} [Group C] [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]

private local instance originalSectionGroup (i : C →* planeCompactGroup)
    (ρ : Representation ℂ C D) (S : Subrepresentation (coind i ρ)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- The local transition identity for the original compact representation and its actual
differential. The source is of highest circle weight `k`; the constructed
target is of highest circle weight `k+1`. Normalized parabolic evaluation
and the source normalization determine the transition scalar. -/
theorem real_plane_exchange :
    letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential τ hτ)
    ∀ (i : C →* planeCompactGroup) (ρ : Representation ℂ C D)
    (S : Subrepresentation (coind i ρ))
    (Γplus Γminus : Mat →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
    (T : τ.IntertwiningMap S.toRepresentation) (x t : ℂ)
    (hPplus : ∀ (Y : planeParabolic) (s : S.toSubmodule),
      planeSectionEvaluation i ρ S (Γplus Y.val s) =
        normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (planeSectionEvaluation i ρ S s))
    (hPminus : ∀ (Y : oppositePlaneParabolic) (s : S.toSubmodule),
      planeSectionEvaluation i ρ S (Γminus Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (planeSectionEvaluation i ρ S s))
    (hKplus : ∀ (X : compactLie) (w : W), Γplus X.val (T w) = T ⁅X, w⁆)
    (hKminus : ∀ (X : compactLie) (w : W), Γminus X.val (T w) = T ⁅X, w⁆)
    (hΓplus : ∀ (g : planeCompactGroup) (Y : symmetricTracefree) (s : S.toSubmodule),
      S.toRepresentation g (Γplus Y.val s) =
        Γplus (planeSourceRepresentation g Y).val (S.toRepresentation g s))
    (hΓminus : ∀ (g : planeCompactGroup) (Y : symmetricTracefree) (s : S.toSubmodule),
      S.toRepresentation g (Γminus Y.val s) =
        Γminus (planeSourceRepresentation g Y).val (S.toRepresentation g s))
    (k : ℕ) (hk : 2 ≤ k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hv : planeSectionEvaluation i ρ S (T v) ≠ 0) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (A : S.toSubmodule →ₗ[ℂ] S.toSubmodule)
    (hA : ∀ Y, A.comp (Γplus Y) = (Γminus Y).comp A)
    (hT : A.comp T.toLinearMap = T.toLinearMap)
    (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0),
    ∃ j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap
        S.toRepresentation,
      j ≠ 0 ∧
      (∀ z, planeSectionEvaluation i ρ S (j z) =
        detectionEvaluation ((planeSectionEvaluation i ρ S).comp T.toLinearMap) z.val) ∧
      A.comp j.toLinearMap =
        ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie W :=
    planeCompactDifferential_irreducible τ hτ
  intro i ρ S Γplus Γminus T x t hPplus hPminus hKplus hKminus hΓplus hΓminus
    k hk v P hv vp vm Pp Pm hgen A hA hT hregular
  exact real_plane_exchange_transition i ρ S planeSourceRepresentation τ Γplus Γminus T x t
    hPplus hPminus hKplus hKminus hΓplus hΓminus k hk v P hv vp vm Pp Pm hgen
    (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v)
    (planeTargetRepresentation_val τ hτ (planeCompactDifferential_real τ hτ) k v)
    A hA hT hregular

end ClassicalFPP.SectionFour.RealPlane
