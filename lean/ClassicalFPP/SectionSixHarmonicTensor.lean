import ClassicalFPP.SectionSixCompactProjection
import ClassicalFPP.SectionSixMiddleTensor
import ClassicalFPP.SectionSixPlanePieri
import ClassicalFPP.SectionSixSaturatedTensor

/-! The compact projection from the two harmonic tensor inclusions. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IntegralDatum.Column
variable {K G U A W Y : Type} [Group K]
  [AddCommGroup G] [Module ℂ G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y]
  {R : IntegralDatum} {I : Finset (Fin R.f)} (T : R.Column I)
  {π : Representation ℂ K G} {δ : Representation ℂ K U}
  {η : Representation ℂ K Y} {α : Representation ℂ K A}
  {ρ : Representation ℂ K R.SmallSpace} {ω : Representation ℂ K W}
  {s : Fin R.f → G} {r : G →ₗ[ℂ] Fin R.f → Fin R.f → ℂ}
  {y : R.Tableau → U} {H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ}

local notation "start" => R.r + R.odd.card
local notation "finish" => R.r + T.op.degree R.odd.card

/-- Projecting the whole first-column operation to the target
harmonic shape preserves every filled column. In particular the
adjoint test may be performed entirely on the remaining real axes.
For a split target the inclusion may contain both signed summands. -/
theorem projection_of_harmonic_tensors
    [IsSemisimpleRepresentation (π.tprod δ)]
    (B : LinearMap.BilinForm ℂ R.SmallSpace)
    (hB : ∀ k x y, B (ρ k x) (ρ k y) = B x y)
    (hl : ∀ i, B (Pi.basisFun ℂ _ (R.realAxis i)) = R.lineDual i)
    (a : (Fin R.f → ℂ) →ₗ[ℂ] A) (ha : Function.Injective a)
    (w : W) (hw : w ≠ 0)
    (X : π.IntertwiningMap (α.tprod ρ))
    (hX : ∀ i, X (s i) = a (Pi.basisFun ℂ _ i) ⊗ₜ[ℂ] Pi.basisFun ℂ _ (R.realAxis i))
    (hr : ∀ i j, r (s i) j = if i = j then Pi.basisFun ℂ _ i else 0)
    (U₀ : δ.IntertwiningMap ((columnAction ρ (start)).tprod ω))
    (b : R.Tableau → (⋀[ℂ]^(start) R.SmallSpace) ⊗[ℂ] W)
    (hb : ∀ v, U₀ v = ∑ t, H (y t) v • b t)
    (hplane : ∀ S, b (R.addPlanes S) = R.filledTensor w R.odd.card
      (axisExteriorBasis R.odd.card S))
    (j : η.IntertwiningMap (α.tprod ((columnAction ρ (finish)).tprod ω)))
    (hj : Function.Injective j)
    (hshape : ∀ x v, ∃ u, j u = x ⊗ₜ[ℂ] R.filledTensor w (T.op.degree R.odd.card) v) :
    Nonempty (T.HarmonicProjection π δ η s r y H) := by
  obtain ⟨D, hD⟩ := R.plane_pieri ρ B hB hl T.op
  let F := middleTensor X U₀ D
  obtain ⟨P, hP⟩ := project_to_component F j hj
  let M := TensorProduct.map a (R.filledTensor w (T.op.degree R.odd.card))
  have hM : Function.Injective M :=
    TensorProduct.map_injective_of_flat_flat _ _ ha (R.filledTensor_injective hw _)
  obtain ⟨L, hL⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hM)
  refine ⟨P, L.comp j.toLinearMap, ?_⟩
  intro i _ v hv
  let c := R.firstColumn y H v
  let z := T.op.act R i c
  let e := Pi.basisFun ℂ _ i
  have hU : U₀ v = R.fill R.odd.card c ⊗ₜ[ℂ] w :=
    (hb v).trans (saturated_tensor hv b (R.filledTensor w R.odd.card) hplane)
  obtain ⟨u, hu⟩ := hshape (a e) z
  have he : F (s i ⊗ₜ[ℂ] v) = j u := by
    rw [hu]
    refine (middleTensor_apply X U₀ D (hX i) hU).trans ?_
    rw [hD]
    rfl
  change L (j (P (s i ⊗ₜ[ℂ] v))) = _
  rw [hP _ u he, hu, T.columnTensor_axis _ _ _ i v (hr i)]
  exact LinearMap.congr_fun hL (e ⊗ₜ[ℂ] z)

end IntegralDatum.Column
end ClassicalFPP.SectionSix
