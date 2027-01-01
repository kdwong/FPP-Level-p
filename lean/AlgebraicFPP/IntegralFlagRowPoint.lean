import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagDefiningRow

/-! The action on a real coordinate row agrees with the restriction of
the ambient defining action on every compact point. -/

noncomputable section
open Module Matrix Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.RowRotation
open RationalComodule CompactFactor PlaneRotation TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A I J V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V]
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (A₁)


theorem row_point [FiniteDimensional ℂ (𝔨)]
    (hs : AlgebraicPointsSeparate (A₁)) (hc : ∀ z : A₁, z*z=z → z=0 ∨ z=1)
    (d : TauCeti.Comodule ℂ (A₁) (J → ℂ))
    (X : (𝔨) → Matrix J J ℂ)
    (hd : ∀ t, deriv d t = X t) (u : I → J) (hu : Function.Injective u)
    (hrow : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) (b : Basis I ℂ V)
    {c : TauCeti.Comodule ℂ (A₁) V} (h : MatrixOn c b (fun t ↦ (X t).submatrix u u))
    (k : (A₁) →ₐ[ℂ] ℂ) (i : I) (z : ℂ) (hk : atPoint k c (b i) = z • b i) :
    atPoint k d (Pi.basisFun ℂ J (u i)) = z • Pi.basisFun ℂ J (u i) := by
  letI := d
  letI := c
  let j := b.constr ℂ (fun a ↦ Pi.basisFun ℂ J (u a))
  have hj (a : I) : j (b a) = Pi.basisFun ℂ J (u a) := b.constr_basis ℂ _ a
  have eq : j.rTensor (A₁) ∘ₗ c.coact = d.coact ∘ₗ j := by
    apply colinear_of_lieIntertwining_of_connected hs hc j
    intro t
    suffices he : j ∘ₗ infinitesimal c t = infinitesimal d t ∘ₗ j from
      fun v ↦ LinearMap.congr_fun he v
    apply b.ext
    intro a
    simp only [LinearMap.comp_apply,h t,hj,map_sum,map_smul,Matrix.submatrix_apply]
    rw [show infinitesimal d t = lieAction (B := A₁) (J → ℂ) t from rfl,← deriv_apply,hd]
    funext l
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    by_cases hl : l ∈ Set.range u
    · obtain ⟨l,rfl⟩ := hl
      simp [Pi.single_apply,hu.eq_iff]
    have h0 : X t l (u a) = 0 := Classical.byContradiction fun hn ↦ hl (hrow t l a hn)
    have hne (r) : l ≠ u r := fun he ↦ hl ⟨r,he.symm⟩
    simp [Pi.single_apply,hne,h0]
  rw [← hj,atPoint_natural k j eq,hk,map_smul]

#print axioms row_point
end ClassicalFPP.OrdinaryGrading.RowRotation
