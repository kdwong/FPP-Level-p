import SharedGK.Modules.Basic
import AlgebraicFPP.SpinInitialProjection
import AlgebraicFPP.Symplectic.LocalBicone

/-! Finite decomposition of a compact copy after induction by stages. -/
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


theorem fixes_compact {t : Ray}
    (hE : SectionFive.CompactEvaluationDetermines (X t) (ev t)) :
    letI := μ.action
    letI := (X t).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) (X t).V,
      ∃ (m : ℕ) (U : Fin m → Representations.{0} N.M)
        (i : ∀ k, U k ⟶ N.Z) (p : ∀ k, N.Z ⟶ U k),
        (∀ k, (U k).IsIrreducible) ∧ (∀ k, i k ≫ p k = 𝟙 (U k)) ∧
        ∀ v, linearMap (∑ k, N.projection (p k) t ≫ N.inclusion (i k) t) (f v) = f v := by
  letI := μ.action
  letI := (X t).coaction
  intro f
  obtain ⟨m,U,b,a,hi,hf⟩ := N.tempered.fixes_map ((N.partialEvaluation t).comp f.toLinearMap)
  let i k := b.ι k ≫ a.inv
  let p k := a.hom ≫ b.π k
  refine ⟨m,U,i,p,hi,fun k ↦ by simp [i,p],?_⟩
  let π := ∑ k, N.projection (p k) t ≫ N.inclusion (i k) t
  let g := toComoduleHom (morphism_intertwines π)
  have hg : g.comp f = f := by
    apply hE _ μ.action
    intro v
    rw [← N.evaluation t]
    apply congrArg N.eval
    let L : (X t ⟶ X t) →+ N.Z.V :=
      { toFun := fun q ↦ N.partialEvaluation t (linearMap q (f v))
        map_zero' := map_zero _
        map_add' := fun _ _ ↦ map_add _ _ _ }
    let R : (N.Z ⟶ N.Z) →+ N.Z.V :=
      { toFun := fun q ↦ linearMap q (N.partialEvaluation t (f v))
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change L (∑ k, N.projection (p k) t ≫ N.inclusion (i k) t) =
      N.partialEvaluation t (f v)
    refine Eq.trans ?_ (LinearMap.congr_fun hf v)
    change _ = R (∑ k, a.hom ≫ b.π k ≫ b.ι k ≫ a.inv)
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [N.projector, ← Category.assoc a.hom]
    exact N.partial_induce (p k ≫ i k) t (f v)
  exact fun v ↦ DFunLike.congr_fun hg v

#print axioms fixes_compact
end TemperedStage
end ClassicalFPP.SectionSeven
