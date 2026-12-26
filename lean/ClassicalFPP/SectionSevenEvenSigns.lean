import ClassicalFPP.SectionSevenWordAction
import ClassicalFPP.SectionSevenSignRestriction
import ClassicalFPP.SectionSevenCharacter
import ClassicalFPP.SectionSevenSpinDimensions

/-! The sign representation on the tensor product of two half-spinors
in even split rank, including its two possible volume characters. -/

noncomputable section
open scoped Classical TensorProduct
open Module Representation ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1250000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {c : ℕ} {I : Type} [Fintype I] [LinearOrder I]
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)

def SignFactor.half (e : Fin c ↪ I) (he : Even (Fintype.card I)) (ε : ℂ) :
    SignFactor (Axes.ofClifford F e) (chirality F ε) where
  inclusion := (chirality F ε).subtype
  injective := Submodule.subtype_injective _
  action := Axes.halfLift F e he ε
  equivariant _ _ := rfl

/-- An even product of Clifford generators is invertible on either
volume eigenspace. -/
def pairOperator (he : Even (Fintype.card I)) (ε : ℂ) (i j : I) : End ℂ (chirality F ε) :=
  (((coordinate F i).comp (coordinate F j)).comp (chirality F ε).subtype).codRestrict _
    (fun x ↦ by
      have hh := multiplication_mem_chirality F he (-ε) (Pi.basisFun ℂ I i)
        (multiplication_mem_chirality F he ε (Pi.basisFun ℂ I j) x.property)
      rw [neg_neg] at hh
      exact hh)

theorem pair_inverse (he : Even (Fintype.card I)) (ε : ℂ) (i j : I) :
    (pairOperator F he ε i j).comp (pairOperator F he ε j i) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change coordinate F i (coordinate F j (coordinate F j (coordinate F i x.val))) = x.val
  rw [coordinate_square_apply, map_neg, coordinate_square_apply, neg_neg]

def pairEquiv (he : Even (Fintype.card I)) (ε : ℂ) (i j : I) :
    chirality F ε ≃ₗ[ℂ] chirality F ε :=
  LinearEquiv.ofLinearMap (pairOperator F he ε i j) (pairOperator F he ε j i)
    (pair_inverse F he ε i j) (pair_inverse F he ε j i)

theorem pair_twist (e : Fin c ↪ I) (he : Even (Fintype.card I)) (ε : ℂ)
    (i j : Fin c) (s : Signs c) (x : chirality F ε) :
    pairEquiv F he ε (e i) (e j) ((SignFactor.half F e he ε).action s x) =
      (((s.val i * s.val j).val : ℤ) : ℂ) • (SignFactor.half F e he ε).action s
        (pairEquiv F he ε (e i) (e j) x) := by
  apply Subtype.ext
  let C := Axes.ofClifford F e
  change C.op i (C.op j (C.lift s x.val)) = _ • C.lift s (C.op i (C.op j x.val))
  rw [C.coordinate_lift, map_smul, C.coordinate_lift, Units.val_mul, Int.cast_mul,
    smul_smul, mul_comm]

namespace SplitEven

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (L : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ X)
    (R : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ Y)
    (he : Even (Fintype.card (Fin c))) (ε η : ℂ)
local notation "ι" => Function.Embedding.refl (Fin c)

/-- Even split part of the multiplicity calculation, on the spinors
themselves. The parity of the inducing sign character is the only
restriction. -/
theorem axis_spin (hc : 0 < c) (hL : finrank ℂ (chirality L ε) = spinDimension c)
    (hR : finrank ℂ (chirality R η) = spinDimension c) :
    AxisSpin 0 ((SignFactor.half L ι he ε).representation (SignFactor.half R ι he η)) := by
  have h : c % 2 = 0 := Nat.even_iff.mp (by simpa using he)
  refine ⟨hc, Or.inl rfl, ?_, by omega, ?_, ?_⟩
  · rw [Module.finrank_tensorProduct, hL, hR, Nat.add_zero]
    exact Nat.mul_one _
  · intro _ _ i j _
    let C := pairEquiv L he ε i j
    refine ⟨C.rTensor (chirality R η), fun s w ↦ ?_⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [SignFactor.pure, LinearEquiv.rTensor_tmul]
      rw [show C _ = _ from pair_twist L ι he ε i j s x, ← TensorProduct.smul_tmul']
      rfl
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, smul_add, ha, hb]
  intro _ h'
  obtain ⟨a, ha⟩ := Axes.half_scalar L h' he ε
  obtain ⟨b, hb⟩ := Axes.half_scalar R h' he η
  exact ⟨a*b, SignFactor.scalar _ _ ha hb⟩

end SplitEven
end ClassicalFPP.SectionSeven
