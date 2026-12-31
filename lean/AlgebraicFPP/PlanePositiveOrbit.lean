import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInducingCharacter
import AlgebraicFPP.PlanePositiveSeparation

/-! A compact orbit on the inducing fibre meets the positive strings. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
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

namespace PlaneFlags
variable (F : PlaneFlags P M U r) (a : Grade r)



open SpinClifford InnerConjugacy
variable {l : Fin r → ℕ} {I G : Type} [Fintype I] [Group G]
  {V X W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {R : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r I} {θ : ℂ} {β : Representation ℂ G W}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] (Fin μ.dim → ℂ)} {T : Fin r → End ℂ V}

include K in
theorem positive_orbit (hZ : Z.IsIrreducible)
    (J : PlaneFibre l u R e θ β b T (planeSource (F.flag a) μ) Z.coaction)
    (D : EvenRow l u) (ht : D.HasTorus T)
    (hb : Function.Surjective (TensorProduct.lift b)) (hq : θ * θ = -1)
    (hl : ∀ i, 2 ≤ l i)
    (d : Fin r → m) (hk : ∀ i, rowAction Z.coaction (J.rotation i) = Z.action (d i))
    (hs : PlaneRotation.SmallShifts d)
    (ho : μ.Occurs (F.member Z ν ξ origin a).coaction) :
    ∀ v : Z.V, v ≠ 0 → ∃ (p : B →ₐ[ℂ] ℂ) (n : Fin r → ℕ), J.pr 1 n (atPoint p Z.coaction v) ≠ 0 := by
  let _ := μ.action
  let _ := (F.member Z ν ξ origin a).coaction
  let _ := planeSource (F.flag a) μ
  let _ := Z.coaction
  let ε := restrictionHomEquiv K.complexPoints K.separating μ.action (F.member Z ν ξ origin a).coaction
  obtain ⟨f,hf⟩ := (compactType_occurs_iff_point_occurs K.complexPoints K.separating μ _).mp ho
  letI : Nontrivial ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (F.member Z ν ξ origin a))) := ⟨f,0,hf⟩
  have rec₀ := P.allParameterEvaluations_of_relative M (F.flag a)
    (F.flag a).parabolicData rfl ρ.separates (F.span a) (F.intersection a)
  have hc : ((F.character ν ξ a origin).value : B) = 1 := (F.split a).compact_trivial _
  let π := (F.flag a).parameterEvaluationFixedFibre P.preservesBracket
    (F.character ν ξ a origin) Z μ.action hc
  have hp : Function.Bijective π := (F.flag a).parameterEvaluationFixedFibre_bijective
    P.preservesBracket (F.character ν ξ a origin) Z μ.action hc (rec₀ _ Z μ.action)

  exact J.separates_positive Z hl hZ
    (J.initial_ne_zero D ht hb hq hl (π.comp ε.symm.toLinearMap) (hp.1.comp ε.symm.injective)) d hk hs

#print axioms positive_orbit
end PlaneFlags
end ClassicalFPP.SectionSeven
