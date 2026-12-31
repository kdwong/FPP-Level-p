import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockProjectionMap
import AlgebraicFPP.PlaneDiagonalQuotient

/-! The simultaneous subgroup inside a compact centralizer. -/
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

open SectionSeven SectionSeven.ParityTensor
variable {G H B L : Type} [Group G] [Group H] [Group B] [Group L]
    (X : B →* Matrix J J ℂ) (M : H →* Matrix ι ι ℂ)
    (Y : L →* Matrix ι ι ℂ) (v : G →* B) (u : L →* B)
    (p : G →* H) (ψ : H →* ℤˣ)
    (D : Matrix ι ι ℂ)
    (hi : Function.Injective M)
    (hs : ∀ N, (∃ h, M h = N) ↔ Nᵀ*N=1 ∧ ⁅D,N⁆=0)
    (hy : ∀ N, (∃ t, Y t = N) ↔ Nᵀ*N=1 ∧ N.det=1)
    (hv : ∀ k, (∃ g, v g = k) ↔ ⁅P.frame.gl D,X k⁆=0)
    (hu : ∀ t, X (u t) = P.along (Y t))
    (hp : ∀ g, M (p g) = P.frame.restrict (X (v g)))
    (hd : ∀ h, (M h).det = signValue (ψ h))

include hu hp in
theorem diagonal_image {g : G} {t : L} (e : u t = v g) :
    M (p g) = Y t := by
  rw [hp,←e,hu,P.along_restrict]

include hu hp hy hd in
theorem diagonal_positive (g : G) (e : ∃ t, u t = v g) : ψ (p g) = 1 := by
  obtain ⟨t,ht⟩ := e
  have h : signValue (ψ (p g)) = 1 := by
    rw [←hd,P.diagonal_image X M Y v u p hu hp ht]
    exact ((hy _).mp ⟨t,rfl⟩).2
  rcases Int.units_eq_one_or (ψ (p g)) with h'|h'
  · exact h'
  rw [h',signValue_neg] at h
  norm_num at h

include hi hs hv hu hp in
theorem lift_match (h : H) (t : L) (he : Y t = M h) :
    ∃ g, p g = h ∧ u t = v g := by
  obtain ⟨ho,hc⟩ := (hs _).mp ⟨h,rfl⟩
  obtain ⟨g,hg⟩ := (hv (u t)).mpr (by rw [hu,he,P.along_comm ho];exact hc)
  exact ⟨g,hi ((P.diagonal_image X M Y v u p hu hp hg.symm).trans he),hg.symm⟩

include hi hs hv hu hp hy hd in
theorem diagonal_data (hn : (ParityTensor.diagonal v u).Normal) :
    Nonempty (DiagonalQuotient v u p ψ) := by
  refine diagonal_quotient v u p ψ hn
    (P.diagonal_positive X M Y v u p ψ hy hu hp hd) ?_
  intro h hh
  obtain ⟨t,he⟩ := (hy (M h)).mpr ⟨((hs _).mp ⟨h,rfl⟩).1,by rw [hd,hh,signValue_one]⟩
  obtain ⟨g,hg,hg'⟩ := P.lift_match X M Y v u p D hi hs hv hu hp h t he
  exact ⟨g,hg,t,hg'⟩

#print axioms diagonal_data
end PairedFrame
end ClassicalFPP.OrdinaryGrading
