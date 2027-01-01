import SharedGK.Modules.Basic
import AlgebraicFPP.SpinInitialProjection
import AlgebraicFPP.IntegralFlagCompactCopy
import ClassicalFPP.CompactMultiplicityOneQuotients

/-! A summand mapping onto the prescribed simple quotient. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

open SectionFour SignedOrder Representations
variable {E : Type} [AddCommGroup E] [Module ℂ E] {μ : CompactType A}
    {X Y : Ray → Representations.{0} P.pairCoordinates}
    {ev : ∀ t, (X t).V →ₗ[ℂ] E}
namespace TemperedStage
variable (N : TemperedStage (P := P) X ev)



theorem onto_summand {t : Ray}
    (hE : SectionFive.CompactEvaluationDetermines (X t) (ev t))
    (K : ABPTV.CompactRealization A)
    {J : Representations.{0} P.pairCoordinates} (q : X t ⟶ J)
    (hq : Function.Surjective (linearMap q)) (hs : J.IsIrreducible)
    (hμ : μ.Occurs J.coaction) :
    ∃ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (p : N.Z ⟶ U),
      U.IsIrreducible ∧ i ≫ p = 𝟙 U ∧ Function.Surjective (linearMap (N.inclusion i t ≫ q)) := by
  letI := μ.action
  letI := (X t).coaction
  letI := J.coaction
  obtain ⟨g,hg⟩ := hμ
  obtain ⟨f,hf⟩ := RationalComodule.postcompose_surjective K.linearlyReductive
    (toComoduleHom (morphism_intertwines q)) hq g
  obtain ⟨m,U,i,p,hU,hi,he⟩ := N.fixes_compact (μ := μ) hE f
  have hn : ∃ k, N.inclusion (i k) t ≫ q ≠ 0 := by
    by_contra! h
    have hz : (∑ k, N.projection (p k) t ≫ N.inclusion (i k) t) ≫ q = 0 := by
      simp only [Preadditive.sum_comp,Category.assoc,h,Limits.comp_zero,Finset.sum_const_zero]
    apply hg
    apply LinearMap.ext
    intro v
    change g v = 0
    have hv : linearMap q (f v) = g v := DFunLike.congr_fun hf v
    rw [← hv,← he v]
    exact LinearMap.congr_fun (congrArg linearMap hz) (f v)
  obtain ⟨k,hk⟩ := hn
  exact ⟨U k,i k,p k,hU k,hi k,surjective_of_nonzero_of_irreducible _ hs hk⟩

#print axioms onto_summand
end TemperedStage
end ClassicalFPP.SectionSeven
