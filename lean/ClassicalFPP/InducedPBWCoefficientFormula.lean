import ClassicalFPP.RelativePBWCoordinates
import ClassicalFPP.UniformOppositePBWDeformation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V I J : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  [LinearOrder I] [LinearOrder J]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g}
  (hP : IsCompl P H.toSubmodule)
  (b : Module.Basis I ℂ P) (c : Module.Basis J ℂ H)
  (d : H →ₗ⁅ℂ⁆ Module.End ℂ V)
  (E : compactLieInducedModule H d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V))
  (hE : ∀ (β : I →₀ ℕ) (v : V),
    E (complementPBWMonomial b β • compactLieInducedGenerator H d v) =
      Finsupp.single β v)

include hE in
/-- A PBW coordinate of an induced vector is obtained by applying the
corresponding inducing enveloping coefficient to its inducing vector. -/
theorem inducedPBWCoordinate_apply
    (u : UniversalEnvelopingAlgebra ℂ g) (v : V) (α : I →₀ ℕ) :
    E (u • compactLieInducedGenerator H d v) α =
      (lift ℂ d) (relativePBWCoordinates H hP b c u α) v := by
  let R := relativePBWCoordinates H hP b c
  have hsingle (β : I →₀ ℕ) (w : UniversalEnvelopingAlgebra ℂ H) :
      E (R.symm (Finsupp.single β w) • compactLieInducedGenerator H d v) α =
        (lift ℂ d) ((Finsupp.single β w) α) v := by
    have he : R.symm (Finsupp.single β w) =
        complementPBWMonomial b β *
          TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl w := by
      apply R.injective
      rw [R.apply_symm_apply, relativePBWCoordinates_factor]
    rw [he, mul_smul, compactLieInducedGenerator_balanced, hE]
    by_cases h : α = β
    · subst α
      simp
    · simp [Finsupp.single_eq_of_ne h]
  have hf (f : ((I →₀ ℕ) →₀ UniversalEnvelopingAlgebra ℂ H)) :
      E (R.symm f • compactLieInducedGenerator H d v) α =
        (lift ℂ d) (f α) v := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | single β w => exact hsingle β w
    | add f f' h h' =>
        simpa only [map_add, add_smul, Finsupp.add_apply,
          LinearMap.add_apply] using congrArg₂ (· + ·) h h'
  simpa only [R.symm_apply_apply] using hf (R u)

end ClassicalFPP
