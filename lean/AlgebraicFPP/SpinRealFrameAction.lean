import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SpinProductDerivative
import AlgebraicFPP.SpinTensorTranspose

/-! The commutator on the symmetric off-diagonal matrices in a real frame
is the tensor action on the two defining modules. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 756000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes

variable {n c : ℕ} {L R : Type}
attribute [local instance 100] LieRing.ofAssociativeRing
open RealFrame

section
variable {J : Type} [DecidableEq J] [Fintype J]

theorem matrix_unit_prod (i j k l : J) :
    single i j (1 : ℂ) * single k l 1 = if k = j then single i l 1 else 0 := by
  by_cases h : k = j
  · subst k
    simp
  rw [if_neg h,Matrix.single_mul_single_of_ne (1 : ℂ) i j k (Ne.symm h) 1]

theorem skew_symmetric_commutator {i j k l : J} (hi : l ≠ i) (hj : l ≠ j) :
    ⁅skewUnit i j, symmetricUnit k l⁆ =
      (if k = j then symmetricUnit i l else 0) -
        (if k = i then symmetricUnit j l else 0) := by
  rw [Ring.lie_def]
  simp only [skewUnit,symmetricUnit,sub_mul,mul_sub,add_mul,mul_add,matrix_unit_prod,
    if_neg hi,if_neg hj,if_neg (Ne.symm hi),if_neg (Ne.symm hj)]
  simp only [@eq_comm _ j k, @eq_comm _ i k]
  split_ifs <;> abel

theorem symmetricUnit_comm (i j : J) : symmetricUnit i j = symmetricUnit j i :=
  add_comm _ _

end

theorem definingGenerator_basis (i j k : Fin n) :
    definingGenerator i j (Pi.basisFun ℂ _ k) =
      (if k = j then Pi.basisFun ℂ _ i else 0) -
        (if k = i then Pi.basisFun ℂ _ j else 0) := by
  have h (l : Fin n) : Pi.basisFun ℂ (Fin n) k l = if k = l then 1 else 0 := by
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]
  rw [definingGenerator_apply,h,h]
  split_ifs <;> simp

abbrev vectorPairGenerator (n c : ℕ) :=
  pairGenerator (firstGenerator (c := c) (definingGenerator (n := n)))
    (secondGenerator (n := n) (definingGenerator (n := c)))

variable [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
  (f : RealFrame L R n c)

theorem realFrame_action (T : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) →ₗ[ℂ] Matrix (L ⊕ R) (L ⊕ R) ℂ)
    (ht : ∀ i j, T (pairedBasis n c (i,j)) =
      symmetricUnit (f.axis (.inl i)) (f.axis (.inr j)))
    (p : SpinPlanes n c) (w : (Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) :
    T (vectorPairGenerator n c p w) =
      ⁅skewUnit (f.axis (planeStart p)) (f.axis (planeEnd p)), T w⁆ := by
  let M := skewUnit (f.axis (planeStart p)) (f.axis (planeEnd p))
  have he : T.comp (vectorPairGenerator n c p) =
      (LieAlgebra.ad ℂ _ M).comp T := by
    apply (pairedBasis n c).ext
    rintro ⟨i,j⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply,ht,LieAlgebra.ad_apply]
    dsimp only [M]
    have hu (i : Fin n) (j : Fin c) :
        T (Pi.basisFun ℂ _ i ⊗ₜ[ℂ] Pi.basisFun ℂ _ j) =
          symmetricUnit (f.axis (.inl i)) (f.axis (.inr j)) := by
      simpa only [pairedBasis,Basis.tensorProduct_apply] using ht i j
    cases p with
    | inl p =>
      simp only [planeStart,planeEnd]
      rw [skew_symmetric_commutator (by simp) (by simp)]
      simp only [pairedBasis,Basis.tensorProduct_apply, vectorPairGenerator,pairGenerator_tmul,
        firstGenerator,secondGenerator,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero,
        definingGenerator_basis,TensorProduct.sub_tmul,map_sub,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
      split_ifs <;> simp [hu, -Pi.basisFun_apply]
    | inr p =>
      simp only [planeStart,planeEnd]
      rw [symmetricUnit_comm,skew_symmetric_commutator (by simp) (by simp)]
      simp only [pairedBasis,Basis.tensorProduct_apply, vectorPairGenerator,pairGenerator_tmul,
        firstGenerator,secondGenerator,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add,
        definingGenerator_basis,TensorProduct.tmul_sub,map_sub,Equiv.apply_eq_iff_eq,Sum.inr.injEq]
      split_ifs <;> simp [hu, -Pi.basisFun_apply,symmetricUnit_comm (f.axis (.inl i))]
  exact LinearMap.congr_fun he w

end ClassicalFPP.SectionSeven.Axes
