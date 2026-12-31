import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePreserveRows
import AlgebraicFPP.PlaneFixedColumns
import AlgebraicFPP.PlaneBlockQuotient

/-! The two projections of the ordinary compact Levi at a positive collision. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 310000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable [ρ : P.pairCoordinates.Presentation]
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)


variable {n : ℕ} (b : Fin n ↪ Fin r)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)
local notation "ι" => Fin n × Bool
local notation "U₁" => (S.onList b).pair
local notation "B₁" => rationalStabilizerCoordinate P.adjoint (F.H y)
local notation "v₁" => rationalStabilizerRestriction P.adjoint (F.H y)
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

include W hd hc hy hb in
theorem fixes_positive (k : Gp (C)) :
    (∃ g, (pt (v₁)) g = k) ↔ ⁅(U₁).frame.gl (M₁),array c k⁆=0 := by
  have he := fixes_iff ρ hc c F.L hd F.faithful (F.H y) k
    (W.preserves_rows c hd ρ.separates hc k).2
  rw [W.grade] at he
  rw [S.gl_grade b y (fun i h ↦ le_antisymm (le_of_not_gt (mt (hb _).mpr h)) (hy i))]
  exact he

open SectionSeven.ParityTensor
variable {H : Type} [CommRing H] [HopfAlgebra ℝ H]
local notation "H₁" => ℂ ⊗[ℝ] H

include W hd hc hy hb in
theorem positive_quotient (K : ABPTV.CompactRealization H)
    (d : TauCeti.Comodule ℂ (H₁) ((ι) → ℂ))
    (ψ : (Gp (H₁)) →* ℤˣ)
    (hi : Function.Injective (array d))
    (hs : ∀ N, (∃ h, array d h = N) ↔ Nᵀ*N=1 ∧ ⁅M₁,N⁆=0)
    (ht : ∀ h, (array d h).det = signValue (ψ h))
    (t : H₁) (ht' : ∀ h : Gp (H₁), h.ofConv t = signValue (ψ h))
    (lift : (U₁).Simultaneous c) :
    ∃ p : (Gp (B₁)) →* (Gp (H₁)),
      (∀ g, array d (p g) = (U₁).frame.restrict (array c ((pt (v₁)) g))) ∧
      ∃ V : CompactDiagonal (H₁) (B₁) ψ p, ∀ j, V.q j = 1 →
      array c ((pt (v₁)) j) = (U₁).along (array d (p j)) := by
  have hv := W.fixes_positive S c hd hc b hy hb
  have hX := W.preserves_rows c hd ρ.separates hc
  refine (U₁).block_quotient c d (v₁) ψ (M₁) K hi hs hv
    (rationalStabilizerRestriction_surjective _ _) ht t ht' (faithful c hd)
    ?_ (fun k ↦ (hX k).1) (fun k ↦ (hX k).2) lift
  intro g
  apply S.commutes b hy hb
  rw [←S.gl_grade b y (fun i h ↦ le_antisymm (le_of_not_gt (mt (hb _).mpr h)) (hy i))]
  exact (hv _).mp ⟨g,rfl⟩

#print axioms positive_quotient
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
