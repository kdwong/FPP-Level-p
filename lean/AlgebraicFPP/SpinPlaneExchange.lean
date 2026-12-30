import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneSquare

/-! Multiplication by a Clifford coordinate changes just the weight
on the plane through that coordinate. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
open RealFrame
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (ε δ : ℂ)

def changeFirst (ε : ℂ) : Fin n ⊕ Fin c → ℂ
  | .inl _ => -ε
  | .inr _ => ε

def changeSecond (δ : ℂ) : Fin n ⊕ Fin c → ℂ
  | .inl _ => δ
  | .inr _ => -δ

def coordinateExchange (k : Fin n ⊕ Fin c) : spinTensorSpace F G ε δ ≃ₗ[ℂ]
    spinTensorSpace F G (changeFirst ε k) (changeSecond δ k) :=
  match k with
  | .inl i => (spinAxisEquiv F ε i).rTensor (spinRow G δ)
  | .inr i => (spinAxisEquiv G δ i).lTensor (spinRow F ε)

local notation "Q" k:max => coordinateExchange F G ε δ k
local notation "P" p:max => spinPairGenerator F G ε δ p
local notation "P₁" k:max p:max =>
  spinPairGenerator F G (changeFirst ε k) (changeSecond δ k) p

theorem coordinateExchange_commutes (p : SpinPlanes n c) {k : Fin n ⊕ Fin c}
    (h : k ≠ planeStart p) (g : k ≠ planeEnd p) (x : spinTensorSpace F G ε δ) :
    (Q k) ((P p) x) = (P₁ k p) ((Q k) x) := by
  have he : (Q k).toLinearMap.comp (P p) = (P₁ k p).comp (Q k).toLinearMap := by
    cases k <;> cases p <;>
      simp only [planeStart,planeEnd,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at h g <;>
      ext v w <;>
      simp [spinPairGenerator,pairGenerator_tmul,firstGenerator,secondGenerator,
        coordinateExchange,changeFirst,changeSecond] <;>
      rw [spinAxis_commute _ _ h g]
  exact LinearMap.congr_fun he x

theorem coordinateExchange_reverses (p : SpinPlanes n c) (x : spinTensorSpace F G ε δ) :
    (Q (planeStart p)) ((P p) x) =
      -((P₁ (planeStart p) p) ((Q (planeStart p)) x)) := by
  have he : (Q (planeStart p)).toLinearMap.comp (P p) =
      -((P₁ (planeStart p) p).comp (Q (planeStart p)).toLinearMap) := by
    cases p with
    | inl a =>
      ext v w
      simp [planeStart,spinPairGenerator,pairGenerator_tmul,firstGenerator,secondGenerator,
        coordinateExchange,changeFirst,changeSecond,spinAxis_anticommute F ε a.property, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    | inr a =>
      ext v w
      simp [planeStart,spinPairGenerator,pairGenerator_tmul,firstGenerator,secondGenerator,
        coordinateExchange,changeFirst,changeSecond,spinAxis_anticommute G δ a.property, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  exact LinearMap.congr_fun he x

def dualExchange (k : Fin n ⊕ Fin c) :=
  (coordinateExchange F G ε δ k).symm.dualMap

theorem dualExchange_apply (k : Fin n ⊕ Fin c)
    (l : Dual ℂ (spinTensorSpace F G ε δ)) (x : spinTensorSpace F G ε δ) :
    dualExchange F G ε δ k l ((Q k) x) = l x := by
  change l ((Q k).symm ((Q k) x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem dualExchange_commutes (p : SpinPlanes n c) {k : Fin n ⊕ Fin c}
    (h : k ≠ planeStart p) (g : k ≠ planeEnd p) (l : Dual ℂ (spinTensorSpace F G ε δ)) :
    dualCartanPlane F G (changeFirst ε k) (changeSecond δ k) p
      (dualExchange F G ε δ k l) =
      dualExchange F G ε δ k (dualCartanPlane F G ε δ p l) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (Q k).surjective y
  rw [dualExchange_apply,dualCartanPlane_apply,dualCartanPlane_apply,
    ← coordinateExchange_commutes F G ε δ p h g,dualExchange_apply]

theorem dualExchange_reverses (p : SpinPlanes n c) (l : Dual ℂ (spinTensorSpace F G ε δ)) :
    dualCartanPlane F G (changeFirst ε (planeStart p)) (changeSecond δ (planeStart p)) p
      (dualExchange F G ε δ (planeStart p) l) =
      -(dualExchange F G ε δ (planeStart p) (dualCartanPlane F G ε δ p l)) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (Q (planeStart p)).surjective y
  have h := neg_eq_iff_eq_neg.mpr (coordinateExchange_reverses F G ε δ p x)
  rw [LinearMap.neg_apply,dualExchange_apply,dualCartanPlane_apply,dualCartanPlane_apply,
    ← h,map_neg,dualExchange_apply,mul_neg,neg_neg]

end ClassicalFPP.SectionSeven.Axes
