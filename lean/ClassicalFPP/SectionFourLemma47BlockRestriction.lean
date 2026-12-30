import ClassicalFPP.SectionFourLemma47BlockGeneralLinear
import ClassicalFPP.SectionFourLemma47CompactPhase

/-! Restriction of the compact split stabilizer to the block unitary group. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "C" => WithConv (B →ₐ[ℂ] ℂ)
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "K" => lemma47BlockGeneralLinearGroup (Z := Z) I
local notation "η" => lemma47BlockGeneralLinearEmbedding I e

/-- The restriction of the original native compact point homomorphism
to the split stabilizer. -/
def lemma47SplitCompactNativePoint : C →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (originalNativeSymplecticMatrixCoordinates n).points.comp (BialgHom.mapDomain (r))

include hd he in
/-- A compact split point lies in the actual compact block subgroup. -/
theorem lemma47SplitCompactNativePoint_mem_block (p : C) :
    ∃ x : K, (η) x = lemma47SplitCompactNativePoint I e d p := by
  let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p.ofConv
  let Y := a.val.1.val
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  let g := lemma47SplitCompactNativePoint I e d p
  let u := Units.map E.symm.toMonoidHom g
  have hu : u.val = Matrix.fromBlocks (Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂) 0 0
      (Matrix.blockDiagonal' fun j ↦ (a.val.2 j).val) :=
    lemma47SplitCompact_nativePhaseMatrix I e d hd he p.ofConv
  have h₁ : u.val.toBlocks₁₂ = 0 :=
    (congrArg Matrix.toBlocks₁₂ hu).trans (Matrix.toBlocks_fromBlocks₁₂ _ _ _ _)
  have h₂ : u.val.toBlocks₂₁ = 0 :=
    (congrArg Matrix.toBlocks₂₁ hu).trans (Matrix.toBlocks_fromBlocks₂₁ _ _ _ _)
  let x : K := (compactBlockTopUnit u h₁ h₂, a.val.2)
  have htop : x.1.val = Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂ :=
    (congrArg Matrix.toBlocks₁₁ hu).trans (Matrix.toBlocks_fromBlocks₁₁ _ _ _ _)
  refine ⟨x, Units.ext (E.symm.injective ?_)⟩
  change ((η) x).val.submatrix e e = u.val
  rw [lemma47BlockGeneralLinearEmbedding_matrix, htop]
  exact hu.symm

private def homLift {A L G : Type} [Monoid A] [Monoid L] [Monoid G]
    (f : A →* G) (j : L →* G) (hj : Function.Injective j) (h : ∀ p, ∃ x, j x = f p) : A →* L where
  toFun p := Classical.choose (h p)
  map_one' := hj ((Classical.choose_spec (h 1)).trans ((map_one f).trans (map_one j).symm))
  map_mul' p q := by
    apply hj
    rw [map_mul j, Classical.choose_spec (h (p * q)), Classical.choose_spec (h p),
      Classical.choose_spec (h q), map_mul f]

/-- The compact split stabilizer acts on the block subgroup through its
actual embedding in the ambient compact group. -/
def lemma47SplitCompactIntoBlocks : C →* K :=
  homLift (lemma47SplitCompactNativePoint I e d) (η) (lemma47BlockGeneralLinearEmbedding_injective I e)
    (lemma47SplitCompactNativePoint_mem_block I e d hd he)

theorem lemma47SplitCompactIntoBlocks_comp :
    (η).comp (lemma47SplitCompactIntoBlocks I e d hd he) = lemma47SplitCompactNativePoint I e d :=
  MonoidHom.ext fun p ↦ Classical.choose_spec
    (lemma47SplitCompactNativePoint_mem_block I e d hd he p)

private theorem restriction_blockMatrix (p : C) :
    let x := lemma47SplitCompactIntoBlocks I e d hd he p
    let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p.ofConv
    let Y := a.val.1.val
    Matrix.fromBlocks x.1.val 0 0 (Matrix.blockDiagonal' fun j ↦ (x.2 j).val) =
      Matrix.fromBlocks (Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂) 0 0
        (Matrix.blockDiagonal' fun j ↦ (a.val.2 j).val) := by
  let x := lemma47SplitCompactIntoBlocks I e d hd he p
  have h := DFunLike.congr_fun (lemma47SplitCompactIntoBlocks_comp I e d hd he) p
  have heq := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ g.val.submatrix e e) h
  exact (lemma47BlockGeneralLinearEmbedding_matrix I e x).symm.trans
    (heq.trans (lemma47SplitCompact_nativePhaseMatrix I e d hd he p.ofConv))

/-- On a positive split block, the block-group restriction is the
original orthogonal matrix. -/
theorem lemma47SplitCompactIntoBlocks_positive (p : C) (j : J) :
    ((lemma47SplitCompactIntoBlocks I e d hd he p).2 j).val =
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he p.ofConv).val.2 j).val := by
  have h := congrArg (fun M : Matrix (Z ⊕ Sigma I) (Z ⊕ Sigma I) ℂ ↦
    Matrix.blockDiag' M.toBlocks₂₂ j) (restriction_blockMatrix I e d hd he p)
  simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.blockDiag'_blockDiagonal'] using h

/-- On the residual block the block-group restriction agrees with the
residual native compact point. -/
theorem lemma47SplitCompactIntoBlocks_residual (p : C) {m : ℕ} (f : Z ≃ Fin m) :
    (lemma47SplitCompactIntoBlocks I e d hd he p).1.val =
      (((originalNativeSymplecticMatrixCoordinates m).points
        (toConv (p.ofConv.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom))).val).submatrix f f := by
  have h := congrArg Matrix.toBlocks₁₁ (restriction_blockMatrix I e d hd he p)
  simp only [Matrix.toBlocks_fromBlocks₁₁] at h
  exact h.trans (lemma47SplitResidualCoordinate_nativePhase I e d hd he f p.ofConv).symm

end ClassicalFPP.SectionFour
