import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRealCharacter
import AlgebraicFPP.PlaneFibreFunctional
import AlgebraicFPP.PlaneRootOrientation
import AlgebraicFPP.PlaneSingleMultiplicity
import AlgebraicFPP.RegularSplitWeight

/-! The character of the whole ray follows from the real character of a
single subquotient at the origin and the two-plane coefficient. -/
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
variable [PreconnectedSpace K.K] (F : PlaneFlags P M U r) (a : Grade r)
local notation "p" => (F.flag a).parabolicData.parabolic
local notation "proj" => (F.flag a).parabolicData.projection



open SpinClifford InnerConjugacy
variable {l : Fin r → ℕ} {I G : Type} [Fintype I] [Group G]
  {V X W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {R : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r I} {θ : ℂ} {β : Representation ℂ G W}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] (Fin μ.dim → ℂ)} {T : Fin r → End ℂ V}

include K in
theorem inducing_on_strings
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective (proj))
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ z, ζ (complexificationConjugation g z) = conj (ζ z))
    (hk : ∀ z : P.k, ζ z.val = 0)
    (hζ : ∀ z : p, ζ z.val = ξ ((F.split a).projection z))
    (H : PositiveCartan (ℂ ⊗[ℝ] g)) (hH : P.StableCartan H)
    (hh : H.h ≤ p) (hn : positiveRootSubalgebra H.h H.positiveElement ≤ p)

    (J : PlaneFibre l u R e θ β b T (planeSource (F.flag a) μ) Z.coaction)
    (D : EvenRow l u) (ht : D.HasTorus T)
    (hb : Function.Surjective (TensorProduct.lift b)) (hq : θ * θ = -1)
    (hl : ∀ i, 2 ≤ l i)
    (k : Fin r → H.h)
    (hrot : ∀ i, rowAction Z.coaction (J.rotation i) =
      Z.action (proj (LieSubalgebra.inclusion hh (k i))))
    (hroot : PlaneRotation.Oriented H (p) (Z.action.comp (proj)) k)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hχ : ∃ C : PositiveCartan (ℂ ⊗[ℝ] g), C.HasRealInfinitesimalCharacter Y.action)
    (ho : μ.Occurs (F.member Z ν ξ origin a).coaction)
    (hsub : IsSubquotient Y (F.member Z ν ξ origin a)) :
    Nonempty (InducingWeight (F.flag a) Z (F.split a) ν ξ) := by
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

  obtain ⟨η,f,h₀,he,hzn⟩ := J.functional H (p) hh hn D ht hb hq hl
    (π.comp ε.symm.toLinearMap) (hp.1.comp ε.symm.injective) (Z.action.comp (proj)) k hrot hroot
  obtain ⟨C,Λ,hΛ⟩ := hχ
  obtain ⟨i⟩ := C.chamber_conjugacy H
  exact F.inducing Z ν ξ K a hZ hproj ζ hr hk hζ H hH hh hn η f h₀ he hzn hY
    ⟨i.parameter Λ,by rw [i.character]; exact hΛ⟩ hsub

#print axioms inducing_on_strings
end PlaneFlags
end ClassicalFPP.SectionSeven
