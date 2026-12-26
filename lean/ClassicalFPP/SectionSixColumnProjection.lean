import ClassicalFPP.SectionSixColumnSupport

/-! The compact projection before restriction to the real axes. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
namespace IntegralDatum.Column

variable {G U V W K : Type} [Group K] [AddCommGroup G] [Module ℂ G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {R : IntegralDatum} {I : Finset (Fin R.f)} {T : R.Column I}
  {π : Representation ℂ K G} {δ : Representation ℂ K U} {η : Representation ℂ K V}
  {s : Fin R.f → G} {r : G →ₗ[ℂ] Fin R.f → Fin R.f → ℂ}
  {y : R.Tableau → U} {H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ}

/-- On the saturated subspace all nonzero tableau coefficients have
the prescribed positive plane degrees. -/
def Saturated (y : R.Tableau → U) (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (v : U) : Prop :=
  ∀ t, H (y t) v ≠ 0 → t.Prescribed

/-- The full compact tensor map to a harmonic shape, together with
its coefficients on real axes. The other terms in the tensor map,
including the plane terms, are retained on all isotypic summands. -/
structure HarmonicProjection (T : R.Column I)
    (π : Representation ℂ K G) (δ : Representation ℂ K U) (η : Representation ℂ K V)
    (s : Fin R.f → G) (r : G →ₗ[ℂ] Fin R.f → Fin R.f → ℂ)
    (y : R.Tableau → U) (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) where
  project : (π.tprod δ).IntertwiningMap η
  read : V →ₗ[ℂ] T.Target
  columns : ∀ i ∈ I, ∀ v, Saturated y H v →
    read (project (s i ⊗ₜ[ℂ] v)) = T.columnTensor r (R.firstColumn y H) (s i ⊗ₜ[ℂ] v)

namespace HarmonicProjection
variable (F : T.HarmonicProjection π δ η s r y H)
  {ρ : Representation ℂ K W} (e : δ.Equiv ρ)

/-- First transport the lowest summand and apply the compact
intertwiner, then take the indicated real-axis coefficients. -/
def coefficients : (G ⊗[ℂ] W) →ₗ[ℂ] T.Target :=
  F.read.comp (F.project.comp (e.symm.toIntertwiningMap.lTensor π)).toLinearMap

theorem coefficients_axis (i : Fin R.f) (hi : i ∈ I) (w : W) (hw : Saturated y H (e.symm w))
    (h : ∀ j, r (s i) j = if i = j then Pi.basisFun ℂ _ i else 0) :
    F.coefficients e (s i ⊗ₜ[ℂ] w) =
      Pi.basisFun ℂ _ i ⊗ₜ[ℂ] T.op.act R i (R.firstColumn y H (e.symm w)) := by
  change F.read (F.project (s i ⊗ₜ[ℂ] e.symm w)) = _
  rw [F.columns i hi _ hw]
  exact T.columnTensor_axis r _ _ i _ h

theorem coefficients_zero {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ K Y) (h : ¬ Occurs τ η)
    (x : G ⊗[ℂ] W) (hx : x ∈ isotypic τ (π.tprod ρ)) :
    F.coefficients e x = 0 := by
  let j := F.project.comp (e.symm.toIntertwiningMap.lTensor π)
  have hm : j x ∈ isotypic τ η := intertwiner_mem_isotypic τ j hx
  rw [isotypic_eq_bot_of_absent h, Submodule.mem_bot] at hm
  exact (congrArg F.read hm).trans (map_zero _)

end HarmonicProjection
end IntegralDatum.Column
end ClassicalFPP.SectionSix
