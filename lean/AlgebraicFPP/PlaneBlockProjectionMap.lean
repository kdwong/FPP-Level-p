import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalRows
import AlgebraicFPP.PlaneSpreadMatrix
import AlgebraicFPP.PlaneRowConjugation

/-! The projection from the compact Levi to the full product of orthogonal blocks. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)

variable {G H : Type} [Group G] [Group H]
    (X : G →* Matrix J J ℂ) (M : H →* Matrix ι ι ℂ)
    (D : Matrix ι ι ℂ)
    (hi : Function.Injective M)
    (hs : ∀ N, (∃ h, M h = N) ↔ Nᵀ*N=1 ∧ ⁅D,N⁆=0)
    (hx : ∀ g, ⁅P.frame.gl 1,X g⁆ = 0)
    (hq : ∀ g, Q * X g = X g * Q)
    (ho : ∀ g, (X g)ᵀ * X g = 1)
    (hc : ∀ g, ⁅P.frame.gl D,X g⁆ = 0)

include hi hs hx hq ho hc in
theorem block_projection :
    ∃ p : G →* H, ∀ g, M (p g) = P.frame.restrict (X g) := by
  have h (g : G) : ∃ u, M u = P.frame.restrict (X g) :=
    (hs _).mpr ⟨P.orthogonal_on_rows _ (hx g) (hq g) (ho g),
      (P.restricted_comm _ (hx g) (hq g) (ho g) D).mp (hc g)⟩
  choose p hp using h
  have h₁ : p 1 = 1 := by
    apply hi
    rw [hp,map_one,map_one,HyperbolicFrame.restrict,Matrix.mul_one,P.frame.dual]
  have hm (x y) : p (x*y) = p x * p y := by
    apply hi
    rw [hp,map_mul,map_mul,hp,hp,P.frame.restrict_mul _ _ (hx x)]
  exact ⟨⟨⟨p,h₁⟩,hm⟩,hp⟩

#print axioms block_projection
end PairedFrame
end ClassicalFPP.OrdinaryGrading
