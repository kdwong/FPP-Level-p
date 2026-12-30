import SharedGK.Modules.Basic

noncomputable section
open Module
set_option autoImplicit false

namespace ClassicalFPP.SectionFour
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (c : V →ₗ[ℂ] (I → ℂ)) (v : I → V)

def axisExpansion : (I → ℂ) →ₗ[ℂ] V where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z x := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,smul_smul,smul_eq_mul]

variable (hd : ∀ i, c (v i) = Pi.single i 1)
    (hs : ∀ x, x = ∑ i, c x i • v i)

def prescribedEquiv (hd : ∀ i, c (v i) = Pi.single i 1)
    (hs : ∀ x, x = ∑ i, c x i • v i) : V ≃ₗ[ℂ] (I → ℂ) where
  toLinearMap := c
  invFun := axisExpansion v
  left_inv x := (hs x).symm
  right_inv x := by
    change c (∑ i, x i • v i) = x
    rw [map_sum]
    simp only [map_smul,hd]
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

def prescribedBasis (hd : ∀ i, c (v i) = Pi.single i 1)
    (hs : ∀ x, x = ∑ i, c x i • v i) : Basis I ℂ V :=
  (Pi.basisFun ℂ I).map (prescribedEquiv c v hd hs).symm

theorem prescribedBasis_apply (i : I) :
    prescribedBasis c v hd hs i = v i := by
  change (∑ j, (Pi.basisFun ℂ I i) j • v j) = v i
  simp [Pi.basisFun_apply, Pi.single_apply]

end ClassicalFPP.SectionFour
