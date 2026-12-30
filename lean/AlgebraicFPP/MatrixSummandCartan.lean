import AlgebraicFPP.CompactIdealCoefficient
import AlgebraicFPP.Symplectic.WeightedTrace
import AlgebraicFPP.Symplectic.FibreRealization
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! A sum of general linear ideals inside the complexified Levi. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (V : BottomLayerCartan D Q)
  {S L : Type} [LieRing S] [LieAlgebra ℂ S] [LieRing L] [LieAlgebra ℂ L]
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ}
  (M : Realization L w) (E : (L × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : I → D.h)
  (ha : ∀ i, ∃ X : L, M.matrix X = single i i 1 ∧
    LieSubalgebra.inclusion Q.cartan_le_levi (V.includeCompact (a i)) = E (X,0))

local notation "j₀" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "j₁" => (j₀).toLinearMap.comp V.includeCompact
local notation "f₁" => (LieHom.fst ℂ L S).comp E.symm.toLieHom
local notation "f₂" => (LieHom.snd ℂ L S).comp E.symm.toLieHom
local notation "p₁" => M.matrix.comp (f₁)
variable [IsLieAbelian Q.C.h]
include ha

/-- Every diagonal axis of the summand is in the compact Cartan.
Consequently the full Cartan has diagonal image on this summand. -/
theorem summand_diagonal (H : Q.C.h) : Matrix.IsDiag ((p₁) ((j₀) H)) := by
  intro i k hik
  obtain ⟨x,hx,hi⟩ := ha i
  have hu : (p₁) ((j₀) (V.includeCompact (a i))) = single i i 1 := by
    change M.matrix (E.symm ((j₀) (V.includeCompact (a i)))).1 = _
    rw [hi,E.symm_apply_apply,hx]
  have hc : ⁅single i i (1 : ℂ),(p₁) ((j₀) H)⁆ = 0 := by
    rw [← hu,← (p₁).map_lie,← (j₀).map_lie,LieModule.IsTrivial.trivial,map_zero,map_zero]
  rw [Ring.lie_def,sub_eq_zero] at hc
  have h := congrArg (fun Y : Matrix I I ℂ ↦ Y i k) hc
  simpa only [single_mul_apply_same,one_mul,mul_single_apply_of_ne _ _ _ _ _ hik.symm] using h

/-- A Cartan vector supported in the given summand is the linear
combination of its diagonal axes with its own diagonal entries. -/
theorem summand_combination (T : D.h) (ht : (f₂) ((j₁) T) = 0) :
    T = ∑ i, (p₁) ((j₁) T) i i • a i := by
  let X : Matrix I I ℂ := (p₁) ((j₁) T)
  have hd : X.IsDiag := M.summand_diagonal V E a ha (V.includeCompact T)
  have hj : Function.Injective (j₁) := by
    intro H U h
    have hu : (V.includeCompact H).val = (V.includeCompact U).val :=
      congrArg (fun Z : Q.l ↦ Z.val) h
    rw [V.include_eq,V.include_eq] at hu
    exact Subtype.ext (Subtype.ext hu)
  have hs (i : I) : (p₁) ((j₁) (a i)) = single i i 1 ∧ (f₂) ((j₁) (a i)) = 0 := by
    obtain ⟨Y,hY,hi⟩ := ha i
    change M.matrix (E.symm ((j₀) (V.includeCompact (a i)))).1 = _ ∧
      (E.symm ((j₀) (V.includeCompact (a i)))).2 = 0
    rw [hi,E.symm_apply_apply]
    exact ⟨hY,rfl⟩
  apply hj
  apply E.symm.injective
  apply Prod.ext
  · apply M.inj
    change X = (p₁) ((j₁) (∑ i, X i i • a i))
    have hi (i : I) := (hs i).1
    simp only [map_sum,map_smul,hi]
    calc
      X = Matrix.diagonal (diag X) := hd.diagonal_diag.symm
      _ = ∑ i, single i i (diag X i) := (sum_single_eq_diagonal _).symm
      _ = _ := by simp [smul_single]
  change (f₂) ((j₁) T) = (f₂) ((j₁) (∑ i, X i i • a i))
  have hi (i : I) := (hs i).2
  simp only [ht,map_sum,map_smul,hi,smul_zero,Finset.sum_const_zero]

end PolarRestriction.Fibre.Realization

end ClassicalFPP
