import ClassicalFPP.SectionFiveQuaternionicGradingReal
import ClassicalFPP.SectionFiveMinusculeOpposite

/-! Cartan stability of the original content-defined root parabolic. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra LieModule ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ
local notation "h" => minusculeCartan (I := I)

private theorem root_parabolic_preserved (f : spC ≃ₗ⁅ℂ⁆ spC)
    (hf : ∀ T : h, f T.val = T.val) (a : I → ℝ) {X : spC}
    (hX : X ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a)) :
    f X ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) := by
  let F : spC →ₗ⁅ℂ,h⁆ spC :=
    { toLinearMap := f.toLinearMap
      map_lie' := by intro T X; change f ⁅T.val, X⁆ = ⁅T.val, f X⁆; rw [f.map_lie, hf T] }
  change X ∈ ⨆ χ : Module.Dual ℂ h,
    ⨆ (_ : 0 ≤ (χ (symplecticDiagonalParameter a)).re), rootSpace h (χ : h → ℂ) at hX
  change f X ∈ ⨆ χ : Module.Dual ℂ h,
    ⨆ (_ : 0 ≤ (χ (symplecticDiagonalParameter a)).re), rootSpace h (χ : h → ℂ)
  induction hX using LieSubmodule.iSup_induction' with
  | zero => simp only [map_zero]; exact zero_mem _
  | add X Y _ _ hX hY => rw [map_add]; exact add_mem hX hY
  | mem χ X hX =>
    by_cases hχ : 0 ≤ (χ (symplecticDiagonalParameter a)).re
    · have hx : X ∈ rootSpace h (χ : h → ℂ) := by simpa [hχ] using hX
      apply LieSubmodule.mem_iSup_of_mem χ
      apply LieSubmodule.mem_iSup_of_mem hχ
      exact (LieModule.map_genWeightSpace_le F) (LieSubmodule.mem_map_of_mem hx)
    · have hz : X = 0 := by simpa [hχ] using hX
      simp only [hz, map_zero]; exact zero_mem _

variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "θ" => complexificationLieEquiv (quaternionicSymplecticCartan ε hε)

theorem quaternionicGradedParabolic_theta (a : I → ℝ) (X : ℂ ⊗[ℝ] g₀) :
    (θ) X ∈ quaternionicGradedParabolic ε hε a ↔ X ∈ quaternionicGradedParabolic ε hε a := by
  let f := ((E).symm.trans (θ)).trans (E)
  let H := (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)
  have hf (T : h) : f T.val = T.val := by
    apply Subtype.ext
    change ((E) ((θ) ((E).symm T.val))).val = T.val.val
    rw [quaternionicSymplecticComplexification_theta ε hε _, (E).apply_symm_apply]
    have hmat : T.val.val = Matrix.diagonal
        (nativeSignedDiagonal (fun i ↦ T.val.val (.inl i) (.inl i))) :=
      (congrArg Subtype.val (minusculeCartan_eq_levi T)).trans (symplecticLevi_diagonal_matrix _)
    have hc : Commute H T.val.val := by
      dsimp only [H]
      rw [quaternionicSignatureForm_complex, hmat]
      exact Matrix.commute_diagonal _ _
    change H * T.val.val * H = T.val.val
    rw [hc.eq, Matrix.mul_assoc]
    exact congrArg (T.val.val * ·) (quaternionicSignatureForm_square ε hε) |>.trans (Matrix.mul_one _)
  have hfi (T : h) : f.symm T.val = T.val :=
    f.injective ((f.apply_symm_apply T.val).trans (hf T).symm)
  have hp (Y : spC) :
      f Y ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) ↔
        Y ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) := by
    constructor
    · intro hY
      have hi := root_parabolic_preserved f.symm hfi a hY
      rwa [f.symm_apply_apply] at hi
    · exact root_parabolic_preserved f hf a
  change (E) ((θ) X) ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) ↔
    (E) X ∈ nonnegativeRootSubalgebra h (symplecticDiagonalParameter a)
  have he : f ((E) X) = (E) ((θ) X) := by
    change (E) ((θ) ((E).symm ((E) X))) = _
    rw [(E).symm_apply_apply]
  rw [← he]
  exact hp _

theorem quaternionicGradedParabolic_proper (a : I → ℝ) (ha : ∀ i, 0 < a i) (i : I) :
    quaternionicGradedParabolic ε hε a ≠ ⊤ := by
  let Z := minusculeOpposite (minusculeLongRoot i)
  have hz : Z ∉ symplecticSiegelParabolic I := by
    intro hZ
    have he := congrArg (fun M : Matrix I I ℂ ↦ M i i) ((symplecticSiegelParabolic_mem Z).mp hZ)
    change (minusculeOpposite (minusculeLongRoot i)).val (.inr i) (.inl i) = 0 at he
    rw [minusculeOpposite_apply] at he
    change -((symmetricRoot i i).val i i) = 0 at he
    norm_num [symmetricRoot] at he
  intro ht
  have hZ : (E).symm Z ∈ quaternionicGradedParabolic ε hε a := by rw [ht]; trivial
  have hs := quaternionicGradedParabolic_le_siegel ε hε a ha hZ
  change (E) ((E).symm Z) ∈ symplecticSiegelParabolic I at hs
  rw [(E).apply_symm_apply] at hs
  exact hz hs

theorem quaternionicContentParabolic_theta {p q : ℕ} (α : Weight p) (β : Weight q)
    (X : ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :
    complexificationLieEquiv (quaternionicSymplecticCartan (signaturePlaneSign (Fin p) (Fin q))
        (signaturePlaneSign_square (Fin p) (Fin q))) X ∈ quaternionicContentParabolic α β ↔
      X ∈ quaternionicContentParabolic α β :=
  quaternionicGradedParabolic_theta _ _ _ X

theorem quaternionicContentParabolic_proper {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (i : Fin p ⊕ Fin q) :
    quaternionicContentParabolic α β ≠ ⊤ :=
  quaternionicGradedParabolic_proper _ _ _ (quaternionicContentCoordinates_pos hα hβ) i

end ClassicalFPP.SectionFive
