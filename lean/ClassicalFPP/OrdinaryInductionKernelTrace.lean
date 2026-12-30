import ClassicalFPP.ExternalOrdinaryInduction

/-! The half-density of ordinary induction as a trace on the projection kernel. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P L)

/-- The adjoint action on the kernel of the ordinary Levi projection. -/
def kernelAdjoint (X : N.parabolicData.parabolic) :
    Module.End ℂ N.parabolicData.projection.toLinearMap.ker :=
  (((LieAlgebra.ad ℂ N.parabolicData.parabolic X).comp
    N.parabolicData.projection.toLinearMap.ker.subtype).codRestrict _ (fun v ↦ by
      change N.parabolicData.projection ⁅X, v.val⁆ = 0
      rw [LieHom.map_lie, show N.parabolicData.projection v.val = 0 from v.property, lie_zero]))

/-- The defining half-trace may be computed on the kernel of the
Levi projection in the parabolic Lie algebra itself. -/
theorem halfDensity_eq_kernelTrace [FiniteDimensional ℂ g] (X : N.parabolicData.parabolic) :
    N.halfDensity.differential X = (1 / 2 : ℂ) * LinearMap.trace ℂ
      N.parabolicData.projection.toLinearMap.ker (N.kernelAdjoint X) := by
  let R := N.parabolicData
  letI := R.radical_finite
  let i := R.radicalEmbedding.codRestrict R.parabolic.toSubmodule (fun z ↦ by
    have h : R.radicalEmbedding z ∈ LinearMap.range R.radicalEmbedding := ⟨z, rfl⟩
    rw [R.radical_range] at h
    obtain ⟨Y, _, hY⟩ := h
    exact hY ▸ Y.property)
  let j := i.codRestrict R.projection.toLinearMap.ker (fun z ↦ by
    have h : R.radicalEmbedding z ∈ LinearMap.range R.radicalEmbedding := ⟨z, rfl⟩
    rw [R.radical_range] at h
    obtain ⟨Y, hY, he⟩ := h
    have hEq : i z = Y := Subtype.ext he.symm
    change R.projection (i z) = 0
    rw [hEq]
    exact hY)
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      exact R.radical_injective (congrArg (fun z ↦ z.val.val) h)
    · intro v
      have h : v.val.val ∈ LinearMap.range R.radicalEmbedding := by
        rw [R.radical_range]
        exact ⟨v.val, v.property, rfl⟩
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  let E := LinearEquiv.ofBijective j hj
  have h : E.conj (R.radical.action X) = N.kernelAdjoint X := by
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := E.surjective y
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    apply Subtype.ext
    apply Subtype.ext
    exact R.radical_action X v
  rw [N.halfTrace, ← h, LinearMap.trace_conj']

end ClassicalFPP.OrdinaryInduction.NormalizedData
