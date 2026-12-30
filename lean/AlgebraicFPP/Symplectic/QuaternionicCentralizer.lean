import AlgebraicFPP.Symplectic.QuaternionicCrossEntries
import ClassicalFPP.SectionFiveQuaternionicSplitEigenspace

/-! Injectivity of split coordinates on the noncompact centralizer. -/
noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "J" => Fin (s + m) ⊕ Fin s
local notation "I" => J ⊕ J
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv (quaternionicSymplecticCartan ε hε)
local notation "F" => quaternionicSymplecticComplexification ε hε
local notation "V" => quaternionicResidualSplitVector s m
local notation "H" d:max => ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)

/-- The defining matrix coefficient on the paired upper axes. -/
def pairedSplitEntry (i : Fin s) : G →ₗ[ℂ] ℂ where
  toFun X := ((F) X).val (.inl (.inl (i.castAdd m))) (.inl (.inr i))
  map_add' X Y := by rw [map_add]; rfl
  map_smul' a X := by rw [map_smul]; rfl

theorem pairedSplitEntry_split (t : Fin s → ℝ) (i : Fin s) :
    pairedSplitEntry s m i (H t) = (t i : ℂ) := by
  have he : (F) (H t) = (quaternionicResidualSplitElement s m t).val := by
    change quaternionicSymplecticComplexificationMap ε (H t) = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  change ((F) (H t)).val (.inl (.inl (i.castAdd m))) (.inl (.inr i)) = _
  rw [he]
  exact quaternionicResidualSplitElement_entry s m t i

/-- For a noncompact element, an entry between axes of equal sign
vanishes. -/
theorem noncompact_same_sign (X : G) (hx : θ X = -X) (a b : I)
    (h : quaternionicAxisPositive s m a = quaternionicAxisPositive s m b) :
    ((F) X).val a b = 0 := by
  let χ : I → ℂ := Sum.elim (fun i ↦ (ε i : ℂ)) (fun i ↦ (ε i : ℂ))
  have hc (i : I) : χ i = if quaternionicAxisPositive s m i then 1 else -1 := by
    rcases i with ((i|i)|(i|i)) <;> simp [χ, quaternionicAxisPositive, signaturePlaneSign]
  have he := quaternionicSymplecticComplexification_theta ε hε X
  rw [hx, map_neg, quaternionicSignatureForm_complex] at he
  have ha := congrArg (fun M : Matrix I I ℂ ↦ M a b) he
  change -((F) X).val a b = (Matrix.diagonal χ * ((F) X).val * Matrix.diagonal χ) a b at ha
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hc, hc, h] at ha
  split_ifs at ha <;> simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg] at ha <;>
    linear_combination -ha / 2

/-- A noncompact element centralizing a regular split element is
determined by its paired matrix coefficients. -/
theorem noncompact_centralizer_zero (d : Fin s → ℝ)
    (hd : ∀ i, d i ≠ 0) (hr : Function.Injective (fun i ↦ d i ^ 2))
    (X : G) (hx : θ X = -X) (hl : ⁅H d, X⁆ = 0)
    (hz : ∀ i, pairedSplitEntry s m i X = 0) : X = 0 := by
  apply (F).injective
  rw [map_zero]
  refine quaternionic_cross_zero s m ((F) X) (noncompact_same_sign s m X hx) ?_ hz
  have he : (F) (H d) = (quaternionicResidualSplitElement s m d).val := by
    change quaternionicSymplecticComplexificationMap ε (H d) = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  have h := (F).map_lie (H d) X
  rw [he, hl, map_zero] at h
  let D := (quaternionicResidualSplitElement s m d).val.val
  let M := ((F) X).val
  have hDM : D * M = M * D := by
    apply sub_eq_zero.mp
    exact congrArg Subtype.val h.symm
  intro i t
  have hm : D.mulVec (M.mulVec (V i t)) = (d i : ℂ) • M.mulVec (V i t) := by
    rw [Matrix.mulVec_mulVec, hDM, ← Matrix.mulVec_mulVec]
    unfold D
    rw [quaternionicResidualSplitVector_eigen, Matrix.mulVec_smul]
  exact ⟨_, quaternionicResidualSplit_eigenvector_eq s m d i (hd i) hr _ hm⟩

end ClassicalFPP.SectionFive
