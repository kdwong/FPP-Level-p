import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactDiagonalData
import AlgebraicFPP.PlaneEvenFrobenius

/-! Separation by translates under the simultaneous special orthogonal subgroup. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.ParityTensor
open RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

local notation "pt" f:arg => pointPullback (F := ℂ) f



variable {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}
    {p : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ)}
    (R : CompactDiagonal A B ψ p)


theorem CompactDiagonal.inject {j k : G B} (he : p j = p k) (hf : R.q j = R.q k) : j=k := by
  apply mul_inv_eq_one.mp
  apply R.trivial
  · rw [map_mul,map_inv,he,mul_inv_cancel]
  rw [map_mul,map_inv,hf,mul_inv_cancel]

theorem CompactDiagonal.mul (d : (G A) → G B) (hd : ∀ h, ψ h = 1 → p (d h) = h ∧ R.q (d h) = 1)
    (x y : G A) (hx : ψ x = 1) (hy : ψ y = 1) :
    d (x*y) = d x * d y := by
  have h : ψ (x*y) = 1 := by rw [map_mul,hx,hy,mul_one]
  apply R.inject
  · rw [map_mul,(hd x hx).1,(hd y hy).1,(hd _ h).1]
  rw [map_mul,(hd x hx).2,(hd y hy).2,(hd _ h).2,one_mul]

variable {K H C J X Y : Type} [Group K] [Group H] [Group C] [Group J]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem positive_cut {φ : K →* ℤˣ} {ψ : H →* ℤˣ} {r : K} (R : Reflection φ r)
    (a : C →* J) (j : K →* H) (p : J →* H) (d : H → J)
    (hj : ∀ k, ψ (j k) = φ k)
    (hd : ∀ h, ψ h = 1 → p (d h) = h)
    (hp : ∀ z k, p z = j k → ∃ c, a c = z)
    (τ : Representation ℂ J Y) (ρ : Representation ℂ C X)
    (e : Y →ₗ[ℂ] X)
    (hk : ∀ c y, e (τ (a c) y) = ρ c (e y))
    (hs : ∀ y, (∀ t, e (τ t y) = 0) → y = 0)
    (y : Y) (hy : ∀ h, ψ h = 1 → e (τ (d h) y) = 0) : y = 0 := by
  apply hs
  intro t
  obtain ⟨k,he⟩ : ∃ k, φ k = ψ (p t) := by
    rcases Int.units_eq_one_or (ψ (p t)) with h|h
    · exact ⟨1,(map_one φ).trans h.symm⟩
    exact ⟨r,R.sign.trans h.symm⟩
  let h := (j k)⁻¹ * p t
  have h₀ : ψ h = 1 := by unfold h; rw [map_mul,map_inv,hj,he,inv_mul_cancel]
  obtain ⟨c,hc⟩ := hp (t * (d h)⁻¹) k (by
    rw [map_mul,map_inv,hd h h₀]; simp [h])
  have h₁ : t = a c * d h := by rw [hc,inv_mul_cancel_right]
  rw [h₁,map_mul,End.mul_apply,hk,hy h h₀,map_zero]

#print axioms positive_cut
end ClassicalFPP.SectionSeven.ParityTensor
