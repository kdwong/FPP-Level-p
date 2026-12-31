import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenEnd

/-! Covariance of the Clifford inclusion used in the reverse compact transition. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W] (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)

/-- The infinitesimal rotation in the plane spanned by the $i$th and
$j$th coordinates, sending the first basis vector to the second. -/
def rotated {V : Type*} [AddCommGroup V] (u : I → V) (i j a : I) : V :=
  (if a = i then u j else 0) - (if a = j then u i else 0)

theorem rotate_coordinate {i j : I} (h : i ≠ j) (a : I) :
    planeJ F i j * coordinate F a - coordinate F a * planeJ F i j =
      rotated (coordinate F) i j a := by
  unfold planeJ
  rw [neg_mul,mul_neg,show ∀ a b : End ℂ X, -a - -b = -(a-b) by intros; abel]
  by_cases hi : a = i
  · subst a
    rw [rotation_commutator_left F h]
    simp [rotated,h]
  by_cases hj : a = j
  · subst a
    rw [rotation_commutator_right F h]
    simp [rotated,h.symm]
  have he : coordinate F i * coordinate F j * coordinate F a =
      coordinate F a * (coordinate F i * coordinate F j) := by
    rw [mul_assoc,coordinate_anticommute F (Ne.symm hj),mul_neg,← mul_assoc,
      coordinate_anticommute F (Ne.symm hi),neg_mul,neg_neg,mul_assoc]
  rw [rotation,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,he,sub_self]
  simp [rotated,hi,hj]

variable {F} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}

/-- A spin coefficient on the odd row of the end, with prescribed
even circle weight. The spin space may contain further spectator axes. -/
structure Row (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (D : Finset I)
    (E : End ℂ W) (K : I → I → End ℂ W) (θ q : ℂ) (p : X →ₗ[ℂ] W) : Prop where
  even : ∀ s, E (p s) = (-θ*q) • p s
  odd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ s, K i j (p s) = p (planeJ F i j s)

/-- The noncompact matrices with the chosen isotropic vector on
the even row transform as the odd vector representation. -/
structure Vector (D : Finset I) (E : End ℂ W) (K : I → I → End ℂ W)
    (θ : ℂ) (L : I → End ℂ W) : Prop where
  even : ∀ a ∈ D, ∀ v, E (L a v) = L a (E v) + θ • L a v
  odd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ a ∈ D, ∀ v,
    K i j (L a v) = L a (K i j v) + rotated L i j a v

def lower (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (D : Finset I)
    (L : I → End ℂ W) (p : X →ₗ[ℂ] W) : X →ₗ[ℂ] W :=
  ∑ a ∈ D, (L a).comp (p.comp (coordinate F a))

theorem lower_apply (s : X) :
    lower F D L p s = ∑ a ∈ D, L a (p (coordinate F a s)) := by
  simp only [lower,LinearMap.sum_apply,LinearMap.comp_apply]

theorem lower_mem (S : Submodule ℂ W) (h : ∀ a ∈ D, ∀ v ∈ S, L a v ∈ S)
    (hp : ∀ x, p x ∈ S) (s : X) : lower F D L p s ∈ S := by
  rw [lower_apply]
  exact S.sum_mem fun a ha ↦ h a ha _ (hp _)

#print axioms rotate_coordinate
end ClassicalFPP.SectionSeven.PlaneEnd
