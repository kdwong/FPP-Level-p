import ClassicalFPP.SectionSixFiniteTypes
import ClassicalFPP.CompactSemisimple

/-! Restriction of a compact tensor map to a harmonic component. -/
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
variable {K U V W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K U} {σ : Representation ℂ K V} {η : Representation ℂ K W}

/-- Split an invariant subspace of a semisimple representation,
preserving the value on every vector of the subspace. -/
theorem invariant_projection [IsSemisimpleRepresentation ρ] (S : Subrepresentation ρ) :
    ∃ P : ρ.IntertwiningMap ρ, (∀ x, P x ∈ S) ∧ ∀ x ∈ S, P x = x := by
  obtain ⟨D, hD⟩ := exists_isCompl S
  have hs : S.toSubmodule ⊔ D.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hD.sup_eq_top
  have h : IsCompl S.toSubmodule D.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hD.inf_eq_bot),
      codisjoint_iff.mpr hs⟩
  let r := S.toSubmodule.projectionOnto D.toSubmodule h
  have hr (x) (hx : x ∈ S) : (r x).val = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left h hx)
  have hz (x) (hx : x ∈ D) : r x = 0 := (Submodule.projectionOnto_apply_eq_zero_iff h).mpr hx
  refine ⟨⟨S.toSubmodule.subtype.comp r, ?_⟩, fun x ↦ (r x).property, hr⟩
  intro k
  apply LinearMap.ext
  intro v
  have hv : v ∈ S.toSubmodule ⊔ D.toSubmodule := by rw [hs]; trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  change (r (ρ k (x + y))).val = ρ k (r (x + y)).val
  simp only [map_add, hz y hy, hz (ρ k y) (D.apply_mem_toSubmodule k hy),
    add_zero, hr x hx, hr (ρ k x) (S.apply_mem_toSubmodule k hx)]

/-- The compact tensor map agrees with a map to the indicated
constituent wherever its value already lies in that constituent.
The ambient representation need not be irreducible. -/
theorem project_to_component [IsSemisimpleRepresentation ρ]
    (F : ρ.IntertwiningMap σ) (j : η.IntertwiningMap σ) (hj : Function.Injective j) :
    ∃ P : ρ.IntertwiningMap η, ∀ x w, F x = j w → P x = w := by
  let S : Subrepresentation ρ :=
    { toSubmodule := j.toLinearMap.range.comap F.toLinearMap
      apply_mem_toSubmodule := by
        intro k x hx
        obtain ⟨w, hw⟩ := (show ∃ w, j w = F x from hx)
        exact ⟨η k w, by
          change j (η k w) = F (ρ k x)
          rw [j.isIntertwining, F.isIntertwining, hw]⟩ }
  obtain ⟨p, hp, h⟩ := invariant_projection S
  obtain ⟨L, hL⟩ := j.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hj)
  have hl (w) : L (j w) = w := LinearMap.congr_fun hL w
  let d := L.comp (F.comp p).toLinearMap
  have hd (v) : j (d v) = F (p v) := by
    obtain ⟨w, hw⟩ := (show ∃ w, j w = F (p v) from hp v)
    change j (L (F (p v))) = _
    rw [← hw, hl]
  refine ⟨⟨d, ?_⟩, ?_⟩
  · intro k
    apply LinearMap.ext
    intro v
    apply hj
    change j (d (ρ k v)) = j (η k (d v))
    rw [hd, j.isIntertwining, hd, p.isIntertwining, F.isIntertwining]
  · intro x w hx
    apply hj
    change j (d x) = _
    rw [hd, h x (show x ∈ S from ⟨w, hx.symm⟩), hx]

/-- Complete reducibility of the original tensor product follows
from rationality and the compact family of points. -/
theorem tensor_semisimple_of_compact_points
    {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (c : RationalRepresentation A U) (d : RationalRepresentation A V) :
    IsSemisimpleRepresentation
      (Representation.tprod ((pointRepresentation c).comp κ) ((pointRepresentation d).comp κ)) := by
  let _ := c
  let _ := d
  let e := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U V
  have h : Representation.tprod ((pointRepresentation c).comp κ) ((pointRepresentation d).comp κ) =
      (pointRepresentation e).comp κ := by
    apply MonoidHom.ext
    intro k
    apply TensorProduct.ext'
    intro x v
    exact (atPoint_tensor (κ k).ofConv c d x v).symm
  rw [h]
  exact restriction_semisimple_of_compactPoints κ hc e

end ClassicalFPP.SectionSix
