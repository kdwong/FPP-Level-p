import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNegativeCentral
import AlgebraicFPP.PlaneSingleMultiplicity
import AlgebraicFPP.PlaneFlagOccurrence

/-! Recovering the central character of the original plane coefficient by compact reciprocity. -/
noncomputable section
open Module Representation ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix
open LieAlgebra
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable (F : PlaneFlags P M U r) {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}


theorem PlaneFlags.negative (a : Grade r) (t : Ray)
    (ho : μ.Occurs (F.member Z ν ξ t a).coaction)
    (hZ : Z.IsIrreducible) (c : B →ₐ[ℂ] ℂ)
    (hc : ∀ q, toConv c * q = q * toConv c)
    (ha : ∀ X, atPoint c M.adjoint X = X)
    (hu : ∀ w, atPoint (c.comp (F.flag a).parabolicData.compact.coordinate.toAlgHom) μ.action w = -w) :
    ∀ w, atPoint c Z.coaction w = -w := by
  let _ := μ.action
  let _ := (F.member Z ν ξ t a).coaction
  let _ := planeSource (F.flag a) μ
  let _ := Z.coaction
  have rec₀ := P.allParameterEvaluations_of_relative M (F.flag a)
    (F.flag a).parabolicData rfl ρ.separates (F.span a) (F.intersection a)
  have h₀ : ((F.character ν ξ a t).value : B) = 1 := (F.split a).compact_trivial _
  let p := (F.flag a).parameterEvaluationFixedFibre P.preservesBracket
    (F.character ν ξ a t) Z μ.action h₀
  have hp : Function.Bijective p := (F.flag a).parameterEvaluationFixedFibre_bijective
    P.preservesBracket (F.character ν ξ a t) Z μ.action h₀ (rec₀ _ Z μ.action)
  obtain ⟨f,hf⟩ := ho
  have hn : ∃ v, p f v ≠ 0 := by
    by_contra! h
    apply hf
    suffices f = 0 by rw [this]; rfl
    apply hp.1
    rw [map_zero]
    ext v
    exact h v
  obtain ⟨v,hv⟩ := hn
  apply Z.negative_of_central_eigenvector hZ c hc ha (p f v) hv
  have e : atPoint c (planeSource (F.flag a) μ) v = -v := by
    refine Eq.trans ?_ (hu v)
    change LinearMap.tensorComponent c.toLinearMap
      (TensorProduct.map LinearMap.id (F.flag a).parabolicData.compact.coordinate.toCoalgHom.toLinearMap
        (μ.action.coact v)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
    rfl
  exact (atPoint_natural c (p f).toLinearMap (p f).map_coact v).trans
    ((congrArg (p f).toLinearMap e).trans (map_neg _ v))

#print axioms PlaneFlags.negative
end ClassicalFPP.SectionSeven
