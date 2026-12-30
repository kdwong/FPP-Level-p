import AlgebraicFPP.PairedQuotientCharacter
import AlgebraicFPP.SphericalFixedLine
import AlgebraicFPP.AdmissibleCharacterLift

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
    {Γ : PairConjugation P} {J : HC.{0} R.pair} {X Y : GK.{0} R.pair}
    {χ ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

open SectionNine

/-- A nonzero invariant pairing with a spherical series identifies the
central character of the opposite series, without a finite generation
assumption on either ordinary induction. -/
theorem spherical_paired_character
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    {M : Subgroup R.K} (F : CompactInduction R M X)
    (hY : HasInfinitesimalCharacter Y.lieAction χ)
    (hJ : HasInfinitesimalCharacter J.obj.lieAction ψ)
    (hsub : J.obj.IsSubquotient X)
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate)
    (B : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (hB : ∀ (Z : l) v w, B (Y.lieAction Z v) w = B v (- X.lieAction (Γ.lie Z) w))
    (y : Y.V) (hk : ∀ k v, B y (X.compactAction k v) = B y v)
    (hb : B y F.spherical = 1) : χ = ψ := by
  have hx (x : X.V) (h : ∀ k, X.compactAction k x = x) :
      ∃ a : ℂ, x = a • F.spherical := ⟨F.value x,F.fixed_line x h⟩
  obtain ⟨C,j,q,u,hj,hq,hu,hne⟩ := admissible_character_lift R ha
    F.finite_multiplicities hsub (fun _ ↦ 1) F.spherical
    (by simpa only [one_smul] using hx) (by simpa only [one_smul] using hs)
  refine character_of_paired_quotient R ha hY hJ j q hq H hH u ?_ ?_ hne B hB y hk ?_
  · intro k
    apply hj
    rw [GK.group,hu,F.fixed]
  · intro x h
    obtain ⟨a,hx'⟩ := hx (GK.linear j x) (fun k ↦ by rw [← GK.group,h])
    refine ⟨a,hj ?_⟩
    rw [map_smul,hu,hx']
  · rw [hu,hb]

end ClassicalFPP.ABPTV
