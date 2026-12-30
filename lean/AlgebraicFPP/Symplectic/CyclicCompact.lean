import AlgebraicFPP.Symplectic.CyclicQuotient
import ClassicalFPP.RationalTwist

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open RationalComodule

variable {B : Type} [CommRing B] [Bialgebra ℂ B] (d : TauCeti.Comodule ℂ B g)
  (hd : EnvelopingCoaction.PreservesBracket d)
  (i : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ g) (χ : GroupLike ℂ B)
  (had : letI := d; ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ x : g,
    coactComponent (tangentFunctional B D) x = ⁅i D, x⁆)
  (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    r (i D) v = tangentFunctional B D (χ : B) • v)

/-- The adjoint action on the enveloping algebra, twisted by the character
of the generating line. -/
@[instance_reducible] def twistedAdjoint : TauCeti.Comodule ℂ B U :=
  letI := EnvelopingCoaction.comodule d hd
  twist (V := U) χ

include had hv in
theorem orbit_differential (D : AlgebraicGroupLieAlgebra ℂ B) (u : U) :
    letI := twistedAdjoint d hd χ
    orbit r v (lieAction U D u) = r (i D) (orbit r v u) := by
  let _ := EnvelopingCoaction.comodule d hd
  change orbit r v (LinearMap.tensorComponent (tangentFunctional B D)
    ((twist (V := U) χ).coact u)) = _
  rw [differential_twist, EnvelopingCoaction.differential_adjoint d hd D (i D) (had D),
    map_add, map_sub, map_smul, orbit_generator, orbit_mul]
  have hi : orbit r v (ι (i D)) = tangentFunctional B D (χ : B) • v := by
    change (extend) (ι (i D)) v = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, hv]
  rw [hi, map_smul]
  exact sub_add_cancel _ _

include had hv in
theorem orbit_kernel (D : AlgebraicGroupLieAlgebra ℂ B) (u : U)
    (hu : u ∈ LinearMap.ker (orbit r v)) :
    letI := twistedAdjoint d hd χ
    lieAction U D u ∈ LinearMap.ker (orbit r v) := by
  let _ := twistedAdjoint d hd χ
  rw [LinearMap.mem_ker, orbit_differential r v d hd i χ had hv, LinearMap.mem_ker.mp hu,
    map_zero]

include had hv in
theorem compact_action
    (T : letI := twistedAdjoint d hd χ; TauCeti.Subcomodule ℂ B U)
    (ht : letI := twistedAdjoint d hd χ; T.carrier = LinearMap.ker (orbit r v)) :
    ∃ c : TauCeti.Comodule ℂ B (LinearMap.range (orbit r v)),
      letI := c
      ∀ D : AlgebraicGroupLieAlgebra ℂ B, action r v (i D) = lieAction _ D := by
  obtain ⟨c,hc⟩ := quotient_action (twistedAdjoint d hd χ) (orbit r v) T ht
  let _ := c
  let _ := twistedAdjoint d hd χ
  refine ⟨c, fun D ↦ LinearMap.ext fun p ↦ ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u, (orbit r v).rangeRestrict u = p := by
    obtain ⟨u,hu⟩ := p.property
    exact ⟨u, Subtype.ext hu⟩
  rw [hc D u]
  exact Subtype.ext (orbit_differential r v d hd i χ had hv D u).symm

end ClassicalFPP.CyclicSpace
