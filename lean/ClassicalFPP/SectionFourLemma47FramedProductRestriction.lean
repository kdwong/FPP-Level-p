import ClassicalFPP.SectionFourLemma47MatrixBlockPoints
import ClassicalFPP.SectionFourLemma47ProductBlockWeights
import ClassicalFPP.SectionFourLemma47SourceCharacter

/-! The actual compact inducing action inside the labelled block groups. -/

noncomputable section
open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "label" => (lemma47ProductBlockLabel (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "g" => (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e)
local notation "P" => (lemma47FramedCompactPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d)
local notation "K" => matrixBlockPoints label
local notation "N" => (originalNativeSymplecticMatrixCoordinates (n + 1)).points
local notation "φ" => ((N).comp (P))

include e d hd he in
private theorem framedCompact_supported (q : WithConv (B →ₐ[ℂ] ℂ)) :
    ((φ) q).val ∈ matrixBlockLie label := by
  let a := lemma47SplitCompactBlockPointsEquiv I₀ e d hd he q.ofConv
  let X := (N (toConv (q.ofConv.comp (r).toAlgHom))).val
  let H := a.val.1.val.toBlocks₁₁ + Complex.I • a.val.1.val.toBlocks₁₂
  let Z := fun i : J₀ ↦ (a.val.2 i).val
  have hX : X.submatrix e e = Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' Z) :=
    lemma47SplitCompact_nativePhaseMatrix I₀ e d hd he q.ofConv
  have h := lemma47CompactIsotropicFrame_on_blockMatrix e X H Z hX
  have hφ : ((φ) q).val.submatrix e e =
      Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' fun i ↦ lemma47CompactFrameBlockInverse i * Z i *
        lemma47CompactFrameBlock i) := by
    change (N (P q)).val.submatrix e e = _
    rw [lemma47FramedCompactPoint_apply, map_mul N, map_mul N, map_inv N, lemma47NativePointOfMatrix_apply]
    exact h
  intro i j hij
  obtain ⟨u, rfl⟩ := e.surjective i
  obtain ⟨v, rfl⟩ := e.surjective j
  change (((φ) q).val.submatrix e e) u v = 0
  rw [hφ]
  rcases u with u | ⟨a, u⟩ <;> rcases v with v | ⟨b, v⟩
  · exact (hij (by simp [lemma47ProductBlockLabel])).elim
  · rfl
  · rfl
  · have hab : a ≠ b := by
      intro he
      exact hij (by simp [lemma47ProductBlockLabel, he])
    rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply, dif_neg hab]

include e d hd he in
private theorem framedCompact_has_product_point (q : WithConv (B →ₐ[ℂ] ℂ)) :
    ∃ x : K, matrixBlockPointsEmbedding label x = (φ) q := by
  apply matrixBlockPointsEmbedding_of_supported label _ (framedCompact_supported e d hd he q)
  rw [← map_inv (φ) q]
  exact framedCompact_supported e d hd he q⁻¹

/-- In its isotropic frame the original compact inducing group acts
through the actual product of general linear block groups. -/
def lemma47FramedCompactIntoProduct : WithConv (B →ₐ[ℂ] ℂ) →* K where
  toFun q := Classical.choose (framedCompact_has_product_point e d hd he q)
  map_one' := by
    apply matrixBlockPointsEmbedding_injective label
    exact (Classical.choose_spec (framedCompact_has_product_point e d hd he 1)).trans
      ((map_one (φ)).trans (map_one (matrixBlockPointsEmbedding label)).symm)
  map_mul' q t := by
    apply matrixBlockPointsEmbedding_injective label
    exact (Classical.choose_spec (framedCompact_has_product_point e d hd he (q * t))).trans
      ((map_mul (φ) q t).trans
        ((congrArg₂ (· * ·)
          (Classical.choose_spec (framedCompact_has_product_point e d hd he q))
          (Classical.choose_spec (framedCompact_has_product_point e d hd he t))).symm.trans
            (map_mul (matrixBlockPointsEmbedding label) _ _).symm))

theorem lemma47FramedCompactIntoProduct_comp :
    (matrixBlockPointsEmbedding label).comp (lemma47FramedCompactIntoProduct e d hd he) = (φ) :=
  MonoidHom.ext (fun q ↦ Classical.choose_spec (framedCompact_has_product_point e d hd he q))

open ClassicalFPP.RationalComodule

/-- The actual inducing action on a compact product constituent is
evaluation at the framed compact point. -/
theorem lemma47FramedCompactIntoProduct_action {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) (q : WithConv (B →ₐ[ℂ] ℂ)) (v : V) :
    matrixBlockPointRepresentation label c (lemma47FramedCompactIntoProduct e d hd he q) v =
      atPoint (P q).ofConv c v := by
  let x := lemma47FramedCompactIntoProduct e d hd he q
  let s := lemma47NativePointOfMatrix (n + 1) (matrixBlockPointsEmbedding label x)
  have h : s = P q := by
    apply lemma47NativePoint_injective (n + 1)
    change (N (lemma47NativePointOfMatrix (n + 1) (matrixBlockPointsEmbedding label x))) = N (P q)
    rw [lemma47NativePointOfMatrix_apply]
    exact DFunLike.congr_fun (lemma47FramedCompactIntoProduct_comp e d hd he) q
  exact congrArg (fun p : WithConv (C →ₐ[ℂ] ℂ) ↦ atPoint p.ofConv c v) h

end ClassicalFPP.SectionFour
