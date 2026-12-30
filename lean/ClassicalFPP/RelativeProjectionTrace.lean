import ClassicalFPP.RelativeProjectionData
import Mathlib.LinearAlgebra.Trace

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RelativeNormalizedInductionData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ g] [FiniteDimensional ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- The parabolic adjoint trace is the sum of the traces on the radical
and on the inducing Levi, evaluated at the projected tangent. -/
theorem trace_ad_eq_radical_add_levi (N : RelativeNormalizedInductionData P L)
    (s : l →ₗ[ℂ] N.parabolic) (hs : ∀ y, N.projection (s y) = y)
    (X : N.parabolic) :
    LinearMap.trace ℂ N.parabolic (LieAlgebra.ad ℂ N.parabolic X) =
      LinearMap.trace ℂ N.radical.V (N.radical.action X) +
        LinearMap.trace ℂ l (LieAlgebra.ad ℂ l (N.projection X)) := by
  let : FiniteDimensional ℂ N.radical.V := N.radical_finite
  let q := N.projection.toLinearMap
  let K := LinearMap.ker q
  have hmem (v : N.radical.V) : N.radicalEmbedding v ∈ K.map N.parabolic.incl.toLinearMap := by
    rw [show K = N.projection.ker.toSubmodule from rfl, ← N.radical_range]
    exact ⟨v, rfl⟩
  let i : N.radical.V →ₗ[ℂ] N.parabolic :=
    N.radicalEmbedding.codRestrict N.parabolic.toSubmodule (fun v ↦ by
      obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp (hmem v)
      exact hy ▸ y.property)
  have hi (v : N.radical.V) : i v ∈ K := by
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hmem v)
    have h : y = i v := Subtype.ext he
    exact h ▸ hy
  let j : N.radical.V →ₗ[ℂ] K := i.codRestrict K hi
  let E : N.radical.V ≃ₗ[ℂ] K := LinearEquiv.ofBijective j ⟨by
    intro v w e
    exact N.radical_injective (congrArg (fun z : K ↦ z.val.val) e), by
    intro y
    have hy : y.val.val ∈ K.map N.parabolic.incl.toLinearMap :=
      Submodule.mem_map_of_mem y.property
    have hy' : y.val.val ∈ LinearMap.range N.radicalEmbedding := N.radical_range.symm ▸ hy
    obtain ⟨v, hv⟩ := hy'
    exact ⟨v, Subtype.ext (Subtype.ext hv)⟩⟩
  let k : N.parabolic →ₗ[ℂ] K := (LinearMap.id - s.comp q).codRestrict K (fun y ↦ by
    change q (y - s (q y)) = 0
    rw [map_sub, show q (s (q y)) = q y from hs (q y), sub_self])
  let r := E.symm.toLinearMap.comp k
  let D := LieAlgebra.ad ℂ N.parabolic X
  have hkr (y : N.parabolic) : i (r y) = y - s (q y) :=
    congrArg Subtype.val (E.apply_symm_apply (k y))
  have hsplit : i.comp r + s.comp q = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change i (r y) + s (q y) = y
    rw [hkr, sub_add_cancel]
  have hr : r.comp (D.comp i) = N.radical.action X := by
    apply LinearMap.ext
    intro v
    apply N.radical_injective
    have hd : D (i v) = i (N.radical.action X v) :=
      Subtype.ext (N.radical_action X v).symm
    change (i (r (D (i v)))).val = (i (N.radical.action X v)).val
    have hz : q (D (i v)) = 0 := hd ▸ hi (N.radical.action X v)
    rw [hkr, hz, map_zero, sub_zero, hd]
  have hq : q.comp (D.comp s) = LieAlgebra.ad ℂ l (N.projection X) := by
    apply LinearMap.ext
    intro y
    change N.projection ⁅X, s y⁆ = ⁅N.projection X, y⁆
    rw [N.projection.map_lie, hs]
  calc
    _ = LinearMap.trace ℂ N.parabolic (D.comp (i.comp r + s.comp q)) := by
      rw [hsplit, LinearMap.comp_id]
    _ = _ := by
      rw [LinearMap.comp_add, map_add]
      change LinearMap.trace ℂ N.parabolic ((D.comp i).comp r) +
        LinearMap.trace ℂ N.parabolic ((D.comp s).comp q) = _
      rw [LinearMap.trace_comp_comm' r (D.comp i), LinearMap.trace_comp_comm' q (D.comp s), hr, hq]

end ClassicalFPP.SectionFour.RelativeNormalizedInductionData
