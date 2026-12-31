import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveQuotient

/-! The inverse image of the small compact subgroup under the positive projection. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 530000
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

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "v₀" => rationalStabilizerRestriction P.adjoint (F.H z)

include W hd hc hy hb hz in
theorem small_stabilizer (a : (Gp (B₀)) → (Gp (B₁))) (ha : ∀ g, (pt (v₁)) (a g) = (pt (v₀)) g) (k : Gp (B₁)) :
    (∃ g, a g = k) ↔
      ⁅planeDiagonal (z ∘ b),(U₁).frame.restrict (array c ((pt (v₁)) k))⁆=0 := by
  have hx : Function.Injective (pt (v₁)) := by
    intro u v e
    apply WithConv.ext
    ext t
    obtain ⟨x,rfl⟩ := rationalStabilizerRestriction_surjective P.adjoint (F.H y) t
    exact AlgHom.congr_fun (congrArg WithConv.ofConv e) x
  have he : (∃ g, a g = k) ↔ ∃ g, (pt (v₀)) g = (pt (v₁)) k := by
    simp_rw [←ha,hx.eq_iff]
  obtain ⟨hq,ho⟩ := W.preserves_rows c hd ρ.separates hc ((pt (v₁)) k)
  have ht := (W.fixes_positive S c hd hc b hy hb _).mp ⟨k,rfl⟩
  have hv := S.commutes b hy hb (array c ((pt (v₁)) k)) (by
    rw [← S.gl_grade b y (fun i h ↦ le_antisymm (le_of_not_gt (mt (hb _).mpr h)) (hy i))]
    exact ht)
  rw [he,fixes_iff ρ hc c F.L hd F.faithful (F.H z) _ ho,W.grade,← S.gl_grade b z hz]
  exact (U₁).restricted_comm _ hv hq ho _

#print axioms small_stabilizer
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
