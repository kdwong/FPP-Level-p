import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndThreshold
import ClassicalFPP.SectionSevenBranching

/-! Only the least local spin type has to be retained at a positive
end parameter. This includes the case of equality of two lowest norms. -/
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
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}


variable {V : Type} [AddCommGroup V] [Module ℂ V] {φ : W →ₗ[ℂ] V}
    {i j : I} {b k : ℕ} {x : ℂ} {s : X}

variable (S : Submodule ℂ W)

/-- Lowest-type retention on the spin row. The competing odd highest
weights have first entry $a+1/2$. The term $N-N₀$ is the excess of
the squared shifted odd norm over the norm of spin. -/
def Retains (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (D : Finset I)
    (E : End ℂ W) (K : I → I → End ℂ W) (θ : ℂ) (k b : ℕ) : Prop :=
  ∀ q : ℝ, (∀ (a : ℕ) (w σ N N₀ : ℝ), |σ| ≤ a + (1/2:ℝ) →
    (k:ℝ) ≤ |w+σ| → (a:ℝ)*(4*b-1+a) ≤ N-N₀ → q^2 + N₀ ≤ w^2 + N) →
    ∀ p : X →ₗ[ℂ] W, Row F D E K θ (q:ℂ) p → (∀ s, p s ∈ S) → ∀ s, p s = 0

variable {S}

theorem Retains.least (hs : Retains S F D E K θ k b)
    (hk : 2 ≤ k) (hkb : k ≤ 2*b+1) (hr : Row F D E K θ ((k:ℂ)-1/2) p) (hp : ∀ s, p s ∈ S) :
    ∀ s, p s = 0 :=
  hs ((k:ℝ)-1/2) (end_lowest hk hkb) p (by push_cast;exact hr) hp

theorem Retains.adjacent (hs : Retains S F D E K θ k b)
    (hk : 2 ≤ k) (hkb : k ≤ 2*b+1)
    (hθ : θ * θ = -1) (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) (hD : D.card = 2*b+1)
    (hp : Row F D E K θ ((k:ℂ)+1/2) p) (he : Evaluation D E K θ L φ i j b x)
    (hvec : Vector D E K θ L)
    (hl : ∀ a ∈ D, ∀ w ∈ S, L a w ∈ S)
    (hp' : ∀ s, p s ∈ S) (hz : isotropic F i j (-θ) s = 0)
    (hne : φ (p s) ≠ 0) : x = (k:ℂ)/2 := by
  have hr := hp.lowered hvec
  rw [show (k:ℂ)+1/2-1 = k-1/2 by ring] at hr
  have hzero := hs.least hk hkb hr (lower_mem S hl hp')
  have h := reverse hθ hi hj hij hD hp he hz
  rw [hzero,map_zero] at h
  have e := (smul_eq_zero.mp h.symm).resolve_right hne
  linear_combination -e / 2

#print axioms Retains.adjacent
end ClassicalFPP.SectionSeven.PlaneEnd
