import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDetKernel
import ClassicalFPP.SectionTenSubgroup

/-! The compact quotient by the paired determinant kernel. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {J H L Y : Type} [Group J] [Group H] [Group L] [Group Y]
    (v : J →* Y) (u : L →* Y) (p : J →* H) (ψ : H →* ℤˣ)

def diagonal : Subgroup J := u.range.comap v

theorem normal_of_conjugation
    (hn : ∀ j l, ∃ t, u t = v j * u l * (v j)⁻¹) :
    (diagonal v u).Normal := by
  constructor
  intro x hx y
  obtain ⟨l,hl⟩ := (show ∃ l, u l = v x from hx)
  obtain ⟨t,ht⟩ := hn y l
  exact (show ∃ t, u t = v (y * x * y⁻¹) from
    ⟨t,by rw [ht,hl,map_mul,map_mul,map_inv]⟩)

structure DiagonalQuotient (v : J →* Y) (u : L →* Y) (p : J →* H) (ψ : H →* ℤˣ) where
  I : Type
  [grp : Group I]
  proj : J →* I
  sign : I →* ℤˣ
  kernel : ∀ j, proj j = 1 ↔ ∃ t, u t = v j
  compatible : ∀ j, ψ (p j) = sign (proj j)
  onto : ∀ h b, ψ h = sign b → ∃ j, p j = h ∧ proj j = b

attribute [instance] DiagonalQuotient.grp

theorem diagonal_quotient
    (hn : (diagonal v u).Normal)
    (hp : ∀ j, (∃ l, u l = v j) → ψ (p j) = 1)
    (ho : ∀ h, ψ h = 1 → ∃ j, p j = h ∧ ∃ l, u l = v j) :
    Nonempty (DiagonalQuotient v u p ψ) := by
  let N := diagonal v u
  letI : N.Normal := hn
  let q := QuotientGroup.mk' N
  have hq (j : J) : q j = 1 ↔ ∃ l, u l = v j := QuotientGroup.eq_one_iff j
  have hh : N ≤ (ψ.comp p).ker := fun j h ↦ hp j h
  let θ := QuotientGroup.lift N (ψ.comp p) hh
  have he (j : J) : ψ (p j) = θ (q j) := rfl
  refine ⟨⟨J ⧸ N,q,θ,hq,he,?_⟩⟩
  intro h b e
  obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨z,hz,hz'⟩ := ho (h * (p j)⁻¹) (by rw [map_mul,map_inv,e,he,mul_inv_cancel])
  exact ⟨z*j,by rw [map_mul,hz,inv_mul_cancel_right],by rw [map_mul,(hq z).mpr hz',one_mul]⟩

#print axioms diagonal_quotient
end ClassicalFPP.SectionSeven.ParityTensor
