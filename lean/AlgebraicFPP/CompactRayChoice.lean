import AlgebraicFPP.CompactRayConstituents

/-! Retaining a specified constituent at the initial parameter. -/

noncomputable section
open Langlands.HarishChandra CategoryTheory Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, by simp⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P}
  {S J : Ray → Representations.{0} P}

/-- Choose a simple constituent at each parameter carrying the same
compact type, retaining the given constituent at the origin. -/
theorem CompactAction.select_constituents (C : CompactAction κ γ S) [Module.Finite ℂ C.F]
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (μ : CompactType A) (ho : Occurs (typeAt κ μ) (compactAt κ (S o)))
    (X : HC.{0} R.pair) (hs : Simple X)
    (hX : Representations.IsSubquotient (ABPTV.inCoordinates R X) (S o))
    (hμ : μ.Occurs (ABPTV.inCoordinates R X).coaction) :
    ∃ Y : Ray → HC.{0} R.pair, Y o = X ∧ (∀ t, Simple (Y t)) ∧
      (∀ t, Representations.IsSubquotient (ABPTV.inCoordinates R (Y t)) (S t)) ∧
      ∀ t, μ.Occurs (ABPTV.inCoordinates R (Y t)).coaction := by
  have h (t : Ray) : ∃ Y : HC.{0} R.pair,
      (t = o → Y = X) ∧ Simple Y ∧
      Representations.IsSubquotient (ABPTV.inCoordinates R Y) (S t) ∧
      μ.Occurs (ABPTV.inCoordinates R Y).coaction := by
    by_cases ht : t = o
    · subst t
      exact ⟨X,fun _ ↦ rfl,hs,hX,hμ⟩
    obtain ⟨Y,hY⟩ := C.simple_constituent hκ μ ho t
    exact ⟨Y,fun he ↦ (ht he).elim,hY⟩
  obtain ⟨Y,hY⟩ := Classical.axiomOfChoice h
  exact ⟨Y,(hY o).1 rfl,fun t ↦ (hY t).2.1,fun t ↦ (hY t).2.2.1,
    fun t ↦ (hY t).2.2.2⟩

end ClassicalFPP.SectionSix
