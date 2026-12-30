import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberPlaneRestriction
import AlgebraicFPP.Symplectic.ChamberExchangeHighest

/-! The highest line on the selected exchange plane, in either order of the two labels. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "S" => (n + 1)
variable (lam : Weight (n + 1)) (lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (hLowestNegativeType : OriginalCompactTypeHighest n lowestNegativeType
      (minusculeRowWeight (fun i ↦ (lam i : ℂ))))

include hLowestNegativeType
local notation "lowestNegativeSymplectic" =>
  (quaternionicCompactSymplecticRepresentation S lowestNegativeType.action)

theorem hExchangeLowestFrame (hlam : Antitone lam)
    (L : (Fin lowestNegativeType.dim → ℂ) → Prop)
    (hL : ∀ w : Fin lowestNegativeType.dim → ℂ, w ≠ 0 →
      (∀ k : Fin S, quaternionicCompactMatrixAction S lowestNegativeType.action
        (minusculeDiagonal (Pi.single k (1 : ℂ))).val w = (lam k : ℂ) • w) → L w)
    (f : Fin 2 ↪ Fin S) :
    ∃ v₀ w : Fin lowestNegativeType.dim → ℂ,
      v₀ ≠ 0 ∧
      (∀ x y : ℂ, quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom f (exchangeH x y, 0)) v₀ =
          ((max (lam (f 0)) (lam (f 1)) : ℕ) * (x : ℂ) +
            (min (lam (f 0)) (lam (f 1)) : ℕ) * (y : ℂ)) • v₀) ∧
      quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom f (exchangeE 0, 0)) v₀ = 0 ∧
      quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom f (exchangeE 1, 0)) v₀ = 0 ∧
      (∀ (K : Submodule ℂ (Fin lowestNegativeType.dim → ℂ)),
        (∀ (X : exchangeLie) z, z ∈ K →
          quaternionicCompactMatrixAction S lowestNegativeType.action
            (exchangePlaneLeviLieHom f (X, 0)) z ∈ K) → v₀ ∈ K → w ∈ K) ∧
      (∀ k : Fin S, quaternionicCompactMatrixAction S lowestNegativeType.action
        (minusculeDiagonal (Pi.single k (1 : ℂ))).val w = (lam k : ℂ) • w) ∧
      L w := by
  as_aux_lemma =>
    let σ : Equiv.Perm (Fin S) :=
      if f 1 < f 0 then Equiv.refl _ else Equiv.swap (f 0) (f 1)
    let b := f.trans σ.symm.toEmbedding
    have hne : f 0 ≠ f 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (f.injective h)
    have hor : b 1 < b 0 ∧ lam (b 1) = max (lam (f 0)) (lam (f 1)) ∧
        lam (b 0) = min (lam (f 0)) (lam (f 1)) := by
      by_cases h : f 1 < f 0
      · have hRowOrder := hlam h.le
        simpa [b, σ, h, max_eq_right hRowOrder, min_eq_left hRowOrder] using h
      · have h' : f 0 < f 1 := (lt_or_gt_of_ne hne).resolve_right h
        have hRowOrder := hlam h'.le
        simpa [b, σ, h, max_eq_left hRowOrder, min_eq_right hRowOrder] using h'
    let g₂ : Matrix.symplecticGroup (Fin 2) ℂ :=
      if f 1 < f 0 then 1 else
        endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))
    have hPermOne : endQuaternionSymplecticHom S (endQuaternionPermutation (Equiv.refl (Fin S))) = 1 := by
      apply Subtype.ext
      ext j k
      change endQuaternionMatrix S (endQuaternionPermutation (Equiv.refl (Fin S))) j k = _
      rw [hNativePermutationEntry]
      cases j <;> simp [Pi.single_apply, Matrix.one_apply]
    have hg₂ : exchangePlanePoint f ℂ g₂ = endQuaternionSymplecticHom S (endQuaternionPermutation σ) := by
      by_cases h : f 1 < f 0
      · simpa only [g₂, σ, if_pos h, hPermOne] using (exchangePlanePoint f ℂ).map_one
      · simpa only [g₂, σ, if_neg h] using hExchangePlanePointSwap f
    obtain ⟨w, hw, hWeight, hCartan, hRoot₀, hRoot₁⟩ := hLowestNegativeExchangeHighest lam lowestNegativeType hLowestNegativeType b hor.1
    let G := lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂)
    let v₀ := G w
    have hG (X : exchangeLie) :
        quaternionicCompactMatrixAction S lowestNegativeType.action
          (exchangePlaneLeviLieHom f (X, 0)) v₀ =
          G (quaternionicCompactMatrixAction S lowestNegativeType.action
            (exchangePlaneLeviLieHom b (X, 0)) w) := by
      have h := hNativePermutationCovariance lowestNegativeType.action σ
        (exchangePlaneLeviLieHom b (X, 0)) w
      rw [hExchangePlaneLeviReindex σ f, ← hg₂] at h
      exact h
    have hInv : lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹) v₀ = w := by
      change (lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹) * G) w = w
      dsimp only [G]
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
      rfl
    have hv₀ : v₀ ≠ 0 := fun h ↦ hw (hInv.symm.trans
      ((congrArg (lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹)) h).trans (map_zero _)))
    refine ⟨v₀, w, hv₀, ?_, ?_, ?_, ?_, hWeight, ?_⟩
    · intro x y
      rw [hG, hCartan, map_smul, hor.2.1, hor.2.2]
    · rw [hG, hRoot₀, map_zero]
    · rw [hG, hRoot₁, map_zero]
    · intro K hK h
      rw [← hInv]
      exact hLowestExchangePlaneStable lowestNegativeType f K hK g₂⁻¹ v₀ h
    · exact hL w hw hWeight

end ClassicalFPP.SectionFive.Chamber
