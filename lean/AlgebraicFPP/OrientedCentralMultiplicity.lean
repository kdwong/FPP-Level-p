import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedCentralTransform
import ClassicalFPP.SectionSixRankOne

/-! Evaluation on a nonzero vector of the testing compact type. -/
noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSix.IntegralDatum
local notation "Ray" => Set.Ici (0 : ℝ)
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  {K T V U : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (τ : Representation ℂ K T) (ρ : Representation ℂ K V)
  {η : Representation ℂ K U}

/-- Restriction to a single vector of the compact type. -/
def columnEval (x : T) : (τ.IntertwiningMap ρ) →ₗ[ℂ] V where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem columnEval_injective [IsIrreducible τ] {x : T} (hx : x ≠ 0) :
    Function.Injective (columnEval τ ρ x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hi | h
  · exact False.elim (hx (hi (hf.trans (map_zero f).symm)))
  · exact h

/-- Scalar integral identities on the full compact representation suffice
on every irreducible multiplicity space. No auxiliary intertwining family
away from the regular value is needed. -/
def CentralIntegral.on_column [IsIrreducible τ] (x : T) (hx : x ≠ 0)
    {B : Ray → ρ.IntertwiningMap η} (F : R.CentralIntegral I (fun t ↦ (B t).toLinearMap)) :
    R.CentralIntegral I (fun t ↦ IntertwiningMap.llcomp τ ρ η (B t)) := by
  let a := columnEval τ ρ x
  let b := columnEval τ η x
  have he : (fun t ↦ IntertwiningMap.llcomp τ ρ η (B t)) =
      fun t ↦ b.leftInverse.comp ((B t).toLinearMap.comp a) := by
    funext t
    apply LinearMap.ext
    intro f
    exact (LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (columnEval_injective τ η hx)) ((B t).comp f)).symm
  exact he.symm ▸ F.transform a b.leftInverse

end ClassicalFPP.SectionSix.IntegralDatum
