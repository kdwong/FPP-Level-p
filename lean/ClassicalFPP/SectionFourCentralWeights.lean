import ClassicalFPP.SectionFourCentralEigenvalue
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalTangent

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g}

private theorem simple_type_map_injective (τ : LeviCompactType B) (X : PairModule.{u} P) :
    letI := τ.action
    letI := X.coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) X.V, f.toLinearMap ≠ 0 → Function.Injective f.toLinearMap := by
  letI := τ.action
  letI := X.coaction
  intro f hf
  rcases τ.simple.2 (kernel f) with h | h
  · apply LinearMap.ker_eq_bot.mp
    simpa only [kernel_toSubmodule, TauCeti.Subcomodule.bot_toSubmodule] using
      congrArg TauCeti.Subcomodule.toSubmodule h
  · exact (hf (LinearMap.ker_eq_top.mp (by
      simpa only [kernel_toSubmodule, TauCeti.Subcomodule.top_toSubmodule] using
        congrArg TauCeti.Subcomodule.toSubmodule h))).elim

private theorem exists_occurring_tangent_eigenvector (X : PairModule.{u} P)
    (τ : LeviCompactType B) (hτ : τ.Occurs X.coaction)
    (T : AlgebraicGroupLieAlgebra ℂ B) (a : ℂ) (u : Fin τ.dim → ℂ) (hu : u ≠ 0)
    (heig : LinearMap.tensorComponent (tangentFunctional B T) (τ.action.coact u) = a • u) :
    ∃ v : X.V, v ≠ 0 ∧ X.action (P.inclusion T) v = a • v := by
  letI := τ.action
  letI := X.coaction
  obtain ⟨f, hf⟩ := hτ
  have hinj := simple_type_map_injective τ X f hf
  refine ⟨f u, fun hz ↦ hu (hinj (hz.trans (map_zero f.toLinearMap).symm)), ?_⟩
  calc
    X.action (P.inclusion T) (f u) = coactComponent (tangentFunctional B T) (f u) :=
      congrArg (fun A : Module.End ℂ X.V ↦ A (f u)) (X.differential T)
    _ = f (coactComponent (tangentFunctional B T) u) := differential_natural T f u
    _ = f (a • u) := congrArg (fun w ↦ f w) heig
    _ = a • f u := f.toLinearMap.map_smul a u

/-- All occurring compact types have the same eigenvalue at a compact-fixed central tangent. -/
theorem occurring_central_tangent_weights_eq (X : PairModule.{u} P) (hX : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate B) (T : AlgebraicGroupLieAlgebra ℂ B)
    (hz : ∀ Y : g, ⁅P.inclusion T, Y⁆ = 0)
    (hfix : ∀ p : B →ₐ[ℂ] ℂ, atPoint p P.adjoint (P.inclusion T) = P.inclusion T)
    (τ σ : LeviCompactType B) (hτ : τ.Occurs X.coaction) (hσ : σ.Occurs X.coaction)
    (a b : ℂ) (u : Fin τ.dim → ℂ) (v : Fin σ.dim → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (heigu : LinearMap.tensorComponent (tangentFunctional B T) (τ.action.coact u) = a • u)
    (heigv : LinearMap.tensorComponent (tangentFunctional B T) (σ.action.coact v) = b • v) :
    a = b := by
  obtain ⟨w, hw, hew⟩ := exists_occurring_tangent_eigenvector X τ hτ T a u hu heigu
  obtain ⟨x, hx, hex⟩ := exists_occurring_tangent_eigenvector X σ hσ T b v hv heigv
  have hs := central_action_eq_of_eigenvector X hX hB (P.inclusion T) hz hfix a w hw hew
  exact smul_left_injective ℂ hx ((hs x).symm.trans hex)

end ClassicalFPP.SectionFour
