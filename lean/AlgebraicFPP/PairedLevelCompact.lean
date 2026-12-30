import AlgebraicFPP.PairedLevelProduct
import AlgebraicFPP.OrthogonalCutSummands
import ClassicalFPP.PairedMatrixRoots
import ClassicalFPP.CartanEigenspaces

/-! Compact entries of the orthogonal centralizer at a nonzero eigenvalue. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


namespace PairedLevel
variable {I : Type} [Fintype I] [DecidableEq I]
  {d : J → ℂ} {a : ℂ} {j : I → J} (E : PairedLevel o s d a j)
  (hd : (φ (Q.grading.val : ℂ ⊗[ℝ] g)).val = Matrix.diagonal d)
  (c : J → Bool)
  (hθ : ∀ X, (φ (complexificationLieEquiv P.theta X)).val = matrixTheta c (φ X).val)
local notation "L" => E.matrixProduct φ (H) hd Q.l (OrthogonalCut.mem_levi Q)
local notation "e₀" => E.equiv φ (H) hd
local notation "c₁" => (c ∘ j)

include hθ in
theorem matrixProduct_compact_entry (X : Q.l) (hx : X.val ∈ P.k) (i k : I)
    (he : ((L).symm X).1 i k ≠ 0) : (c₁) i = (c₁) k := by
  have ht := hθ X.val
  rw [(cartan_compact_iff_complexTheta_fixed P X.val).mp hx] at ht
  rw [matrixProduct_entry] at he
  by_contra hn
  exact he ((matrixTheta_eq_self_iff _ _).mp ht.symm (j i) (j k) hn)

include hθ in
theorem matrixProduct_compact_unit (i k : I) (he : (c₁) i = (c₁) k) :
    ((L) (Matrix.single i k 1,0)).val ∈ P.k := by
  let x := (e₀).symm (Matrix.single i k 1)
  let y : block φ s (H) := ⟨complexificationLieEquiv P.theta x.val,
    block_theta φ s (H) c hθ (OrthogonalCut.grading_compact Q) x.val x.property⟩
  have hm : (e₀) y = matrixTheta (c₁) ((e₀) x) := by
    ext l r
    rw [E.equiv_apply]
    change (φ (complexificationLieEquiv P.theta x.val)).val _ _ = _
    rw [hθ]
    rfl
  have hf : (e₀) x = Matrix.single i k 1 := LieEquiv.apply_symm_apply _ _
  have heq : y = x := by
    apply (e₀).injective
    change (e₀) y = (e₀) x
    rw [hm,hf]
    apply (matrixTheta_eq_self_iff _ _).mpr
    intro l r h
    by_cases hl : l = i
    · subst l
      have hr : r ≠ k := by rintro rfl; exact h he
      simp [Matrix.single_apply,hr,Ne.symm hr]
    simp [Matrix.single_apply,hl,Ne.symm hl]
  rw [matrixProduct_apply]
  change x.val + 0 ∈ P.k
  rw [add_zero]
  exact (cartan_compact_iff_complexTheta_fixed P x.val).mpr (congrArg Subtype.val heq)

end PairedLevel
end ClassicalFPP.CompactFactor
