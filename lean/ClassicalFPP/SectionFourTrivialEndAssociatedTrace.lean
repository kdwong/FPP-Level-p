import ClassicalFPP.SectionFourTrivialEndAssociatedResidual
import ClassicalFPP.SectionFourTrivialAssociatedParameters

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ} {I U : Type} [Fintype I] [LinearOrder I] [Fintype U] [DecidableEq U]
    (e : I ⊕ U ≃ Fin n) (ε : Fin n → Bool) (i : I)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ k, 0 < c k) (hi : Function.Injective c)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation "ι" => fun a : I ⊕ I ↦ endBlockAxes e (Sum.inl a)
local notation "sp" a => LieAlgebra.Symplectic.sp a ℂ
local notation "p" a => lemma47OriginalSplitParabolicLie n a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation "L" a => lemma47SplitLeviPair a
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "restrictCoordinate" a:arg => lemma47SplitCompactComplexRestriction a
local notation "F" => (endCayleyLieEquiv (I := I))
local notation "J" => nativeEndWallLie e ε
local notation "C₀" => {z : I // z ≠ i}

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (q : Fin m ≃ {z : I // z ≠ i}) (z₀ : Fin b) (rev : Bool)
    (hax : ∀ a : Fin m, e (.inl (q a).val) = f (.inl a))
    (hline : e (.inl i) = f (.inr ⟨.inr (.inr z₀), 0⟩))
    (hs : ∀ a : Fin m, ε (e (.inl (q a).val)) = false)
    (hrev : ε (e (.inl i)) = rev)

local notation "P₀" => (Sum.inl i : I ⊕ I)
local notation "Q₀" => (Sum.inr i : I ⊕ I)
local notation "d₀" => c (Sum.inr (Sum.inr z₀))
local notation "s₀" => if rev then -d₀ else d₀

include hc q hax hline hs hrev in
/-- Only the moving line contributes to an original positive fine
determinant fibre in the end stabilizer. The contribution changes
sign when the moving axis is reversed. -/
theorem endWall_signedOriginalFibreTrace (s : ℝ) (hb : 0 < s)
    (Y : endLineStabilizer i) :
    (∑ j : lemma47SplitFibre x s,
      (A (endWallLie e ε ⟨Y.val,Y.property.1⟩)).val j.val j.val) =
        if d₀ = s then (if rev then -endLineCharacter i Y else endLineCharacter i Y) else 0 := by
  classical
  let Z := (F).symm (⟨Y.val,Y.property.1⟩ : sp I)
  let eigenvalue := endLineCharacter i Y
  let fibre : Ax → Prop := fun a ↦ w x a = s
  let diagonal : Ax → ℂ := fun a ↦ (A (J Z)).val a a
  let indices := Finset.univ.filter fibre
  have hindices (a : Ax) : a ∈ indices ↔ fibre a := by simp [indices]
  have hsum : (∑ a : {a : Ax // fibre a}, diagonal a.val) =
      ∑ a : Ax, if fibre a then diagonal a else 0 := by
    calc
      _ = ∑ a ∈ indices, diagonal a := (Finset.sum_subtype indices hindices diagonal).symm
      _ = _ := by simp only [indices, Finset.sum_filter]
  change (∑ a : {a : Ax // fibre a}, diagonal a.val) = _
  rw [hsum]
  change (∑ a : Ax, if w x a = s then (A (J Z)).val a a else 0) = _
  rw [← (σ).sum_comp (fun a : Ax ↦ if w x a = s then (A (J Z)).val a a else 0)]
  simp only [nativeEndWallLie_entry, exchangeAxisSign_sq, one_mul]
  rw [← (endBlockAxes e).sum_comp (fun j : Ax ↦ if w x (σ j) = s then (endSymplecticBlock e Z).val j j else 0)]
  simp only [endSymplecticBlock_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  have hZ : Z.val *ᵥ nativeEndLine i = eigenvalue • nativeEndLine i := endCayley_preimage_line i Y
  have hpos : Z.val P₀ P₀ = eigenvalue := by
    have h := hZ
    rw [nativeEndLine, Matrix.mulVec_single_one] at h
    simpa [Z, Matrix.col_apply, Pi.smul_apply, Pi.single_apply] using congrFun h P₀
  have hneg : Z.val Q₀ Q₀ = -eigenvalue := by
    rw [nativeEnd_dual_row i Z eigenvalue hZ, if_pos rfl]
  have hg := endWall_originalGrades e ε i f c q z₀ rev hax hline hs hrev
  by_cases h : d₀ = s
  · cases rev
    · have hv (j : I ⊕ I) : (if w x (σ (ι j)) = s then Z.val j j else 0) =
          if j = P₀ then eigenvalue else 0 := by
        rw [hg j]
        by_cases hp : j = P₀
        · subst j
          simp [h,hpos]
        · rw [if_neg hp, if_neg hp]
          by_cases hn : j = Q₀
          · rw [if_pos hn]
            simp [h, hb.ne', show -s ≠ s by linarith]
          · simp [hn, hb.ne]
      simp [h, hv, eigenvalue]
    · have hv (j : I ⊕ I) : (if w x (σ (ι j)) = s then Z.val j j else 0) =
          if j = Q₀ then -eigenvalue else 0 := by
        rw [hg j]
        by_cases hn : j = Q₀
        · subst j
          simp [h,hneg]
        · rw [if_neg hn]
          by_cases hp : j = P₀
          · rw [if_pos hp]
            simp [hn, h, show -s ≠ s by linarith]
          · simp [hp, hn, hb.ne]
      simp [h, hv, eigenvalue]
  · have hnegGrade : -d₀ ≠ s := by
      linarith [hc (.inr (.inr z₀))]
    have hv (j : I ⊕ I) : w x (σ (ι j)) ≠ s := by
      rw [hg j]
      by_cases hP : j = P₀ <;> by_cases hQ : j = Q₀ <;> cases rev <;>
        simp [hP, hQ, h, hnegGrade, hb.ne]
    simp [h, hv]

variable {a y : Fin n → ℝ}
    (hp : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a v ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) v)
    (t : Lemma47SplitBlock R j b → ℂ)

local notation "t₀" => if rev then -t (Sum.inr (Sum.inr z₀)) else t (Sum.inr (Sum.inr z₀))

include hc hi q hax hline hs hrev hp in
theorem endWall_associatedDeterminantDifferential (Y : endLineStabilizer i)
    (hY : endWallLie e ε ⟨Y.val,Y.property.1⟩ ∈ p a) :
    (lemma47AssociatedDeterminantParameters f a t).differential
      ⟨endWallLie e ε ⟨Y.val,Y.property.1⟩,hY⟩ = t₀ * endLineCharacter i Y := by
  classical
  rw [lemma47AssociatedDeterminantParameters_differential f c a t _ hp]
  simp only [endWall_signedOriginalFibreTrace e ε i f c hc q z₀ rev hax hline hs hrev _ (hc _) Y,
    hi.eq_iff]
  cases rev <;> simp [mul_ite, mul_comm]

end ClassicalFPP.SectionFour
