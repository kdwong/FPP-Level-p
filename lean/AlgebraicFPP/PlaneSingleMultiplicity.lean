import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactRows
import AlgebraicFPP.PlaneFlags

/-! Multiplicity one on a single inducing fibre. This precedes the
choice of a constituent or of a real infinitesimal character. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
section

variable {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {A K M L Y : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ K A} {μ : Representation ℂ K M} {τ : Representation ℂ K Y}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


theorem CompactPlaneRows.dimension
    (ζ : Dual ℂ A) (R : CompactPlaneRows l I j α μ τ ζ c d)
    (hl : ∀ i, 2 ≤ l i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (p : letI := c; letI := d; V →ₗ[ℂ] Hom ℂ B M L)
    (hi : Function.Injective p) : finrank ℂ V = 1 := by
  let _ := c
  let _ := d
  cases R with
  | leading u U F e β dim torus eigen basis span T φ weight proj =>
    exact (T.on_copies U eigen span p hi).multiplicity_one Complex.I_mul_I hl dim
  | mk u U F e θ square β dim σ D P target torus eigen basis hp T =>
    exact (T.on_copies U eigen hp.spans p hi).multiplicity_one square hl dim

end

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

theorem PlaneFlags.multiplicity (a : Grade r) (t : Ray) (hl : ∀ i, 2 ≤ l i)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g))
    (R : CompactPlaneRows l I j (adjointAt K.complexPoints P.pairCoordinates)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) ζ (planeSource (F.flag a) μ) Z.coaction)
    (ho : μ.Occurs (F.member Z ν ξ t a).coaction) :
    finrank ℂ ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (F.member Z ν ξ t a))) = 1 := by
  let _ := μ.action
  let _ := (F.member Z ν ξ t a).coaction
  let _ := planeSource (F.flag a) μ
  let _ := Z.coaction
  let e := restrictionHomEquiv K.complexPoints K.separating μ.action (F.member Z ν ξ t a).coaction
  obtain ⟨f,hf⟩ := (compactType_occurs_iff_point_occurs K.complexPoints K.separating μ _).mp ho
  letI : Nontrivial ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (F.member Z ν ξ t a))) := ⟨f,0,hf⟩
  have rec₀ := P.allParameterEvaluations_of_relative M (F.flag a)
    (F.flag a).parabolicData rfl ρ.separates (F.span a) (F.intersection a)
  have hc : ((F.character ν ξ a t).value : B) = 1 := (F.split a).compact_trivial _
  let p := (F.flag a).parameterEvaluationFixedFibre P.preservesBracket
    (F.character ν ξ a t) Z μ.action hc
  have hp : Function.Bijective p := (F.flag a).parameterEvaluationFixedFibre_bijective
    P.preservesBracket (F.character ν ξ a t) Z μ.action hc (rec₀ _ Z μ.action)
  exact R.dimension ζ hl (p.comp e.symm.toLinearMap) (hp.1.comp e.symm.injective)

#print axioms PlaneFlags.multiplicity
end ClassicalFPP.SectionSeven
