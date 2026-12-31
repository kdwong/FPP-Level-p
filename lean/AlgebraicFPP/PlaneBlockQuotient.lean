import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRationalParity
import AlgebraicFPP.PlaneSimultaneous

/-! The determinant relation for the compact centralizer of positive blocks. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 240000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q (Fin n × Bool))

open SectionSeven SectionSeven.ParityTensor
open PlaneRotation RationalComodule
variable {A H E : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing H] [HopfAlgebra ℝ H] [CommRing E] [HopfAlgebra ℂ E]
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "H₁" => ℂ ⊗[ℝ] H
local notation "ι" => Fin n × Bool
variable (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] H) ((Fin n × Bool) → ℂ))
    (v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] E)
    (ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ)
    (D : Matrix (Fin n × Bool) (Fin n × Bool) ℂ)

theorem block_quotient (K : ABPTV.CompactRealization H)
    (hi : Function.Injective (array d))
    (hs : ∀ N, (∃ h, array d h = N) ↔ Nᵀ*N=1 ∧ ⁅D,N⁆=0)
    (hv : ∀ k, (∃ g, (pt v) g = k) ↔ ⁅P.frame.gl D,array c k⁆=0)
    (hv' : Function.Surjective v)
    (hd : ∀ h, (array d h).det = signValue (ψ h))
    (t : H₁) (ht : ∀ h : Gp (H₁), h.ofConv t = signValue (ψ h))
    (hci : Function.Injective (deriv c))
    (hx : ∀ g, ⁅P.frame.gl 1, array c ((pt v) g)⁆ = 0)
    (hq : ∀ k, Q * array c k = array c k * Q)
    (ho : ∀ k, (array c k)ᵀ * array c k = 1)
    (lift : P.Simultaneous c) :
    ∃ p : (Gp E) →* (Gp (H₁)), (∀ g, array d (p g) = P.frame.restrict (array c ((pt v) g))) ∧
      ∃ V : CompactDiagonal (H₁) E ψ p, ∀ j, V.q j = 1 →
      array c ((pt v) j) = P.along (array d (p j)) := by
  obtain ⟨p,hp⟩ := P.block_projection (G := Gp E) (H := Gp (H₁))
    ((array c).comp (pt v)) (array d) D hi hs hx (fun g ↦ hq ((pt v) g))
    (fun g ↦ ho ((pt v) g)) (fun g ↦ (hv ((pt v) g)).mp ⟨g,rfl⟩)
  refine ⟨p,hp,?_⟩
  obtain ⟨C,_,_,w,hw,hl,hr,hk⟩ := det_kernel K ψ t ht
  cases lift with
  | @of_group B _ _ _ _ H' hB u hu a ha image ht' he =>
    have hn := normal_of_conjugation (J := Gp E) (L := Gp (ℂ ⊗[ℝ] B)) (Y := Gp (A₁))
      (pt v) (pt u) (fun j ↦ P.normalizes_row c a u hu H'.algebraicPoints hB
        hci image ht' _ (hx j) (hq _) (ho _))
    exact P.compact_diagonal c d a v u p ψ D hi hs ha.image hv he hp hd hn hv'
      ha.faithful w hw hl hr hk

#print axioms block_quotient
end PairedFrame
end ClassicalFPP.OrdinaryGrading
