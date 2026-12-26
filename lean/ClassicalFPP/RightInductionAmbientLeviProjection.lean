import ClassicalFPP.ParabolicCompactPBW
import ClassicalFPP.RationalPointSeparation
import Mathlib.LinearAlgebra.Projection

noncomputable section

open TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- Projection from the ambient Lie algebra onto the Levi, along the
two nilradicals. -/
def ambientLeviProjection : 𝔤 →ₗ[ℂ] Q.l :=
  Q.projection.toLinearMap.comp
    (Q.q.toSubmodule.projectionOnto Q.oppositeRadical.toSubmodule
      Q.isCompl_parabolic_oppositeRadical)

theorem ambientLeviProjection_parabolic (x : Q.q) :
    Q.ambientLeviProjection (x : 𝔤) = Q.projection x := by
  exact congrArg Q.projection
    (Submodule.projectionOnto_apply_left Q.isCompl_parabolic_oppositeRadical x)

theorem ambientLeviProjection_oppositeRadical (x : Q.oppositeRadical) :
    Q.ambientLeviProjection (x : 𝔤) = 0 := by
  change Q.projection
    (Q.q.toSubmodule.projectionOnto Q.oppositeRadical.toSubmodule
      Q.isCompl_parabolic_oppositeRadical (x : 𝔤)) = 0
  rw [Submodule.projectionOnto_apply_right, map_zero]

theorem ambientLeviProjection_levi (x : Q.l) :
    Q.ambientLeviProjection (x : 𝔤) = x := by
  have h := Q.ambientLeviProjection_parabolic (Q.l.inclusion Q.levi_le_parabolic x)
  exact h.trans (Q.projection_levis x)

private theorem exists_parabolic_add_oppositeRadical (x : 𝔤) :
    ∃ y : Q.q, ∃ z : Q.oppositeRadical, (y : 𝔤) + z = x := by
  have hx : x ∈ Q.q.toSubmodule ⊔ Q.oppositeRadical.toSubmodule :=
    Q.isCompl_parabolic_oppositeRadical.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩

/-- The relative PBW projection on the Lie generators is the ambient
Levi projection. -/
theorem envelopingProjection_ι_eq_ambientLeviProjection (x : 𝔤) :
    Q.envelopingProjection (ι x) = ι (Q.ambientLeviProjection x) := by
  obtain ⟨y, z, rfl⟩ := Q.exists_parabolic_add_oppositeRadical x
  have hy : Q.envelopingProjection (ι (y : 𝔤)) = ι (Q.projection y) := by
    rw [← show inc Q.q.incl (ι y) = ι (y : 𝔤) from
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ Q.q.incl y, ← mul_one (inc Q.q.incl (ι y)),
      ParabolicPBW.projection_left, ParabolicPBW.projection_one, mul_one,
      TauCeti.UniversalEnvelopingAlgebra.map_ι]
  have hz : Q.envelopingProjection (ι (z : 𝔤)) = 0 := by
    simpa only [one_mul] using
      ParabolicPBW.projection_right_radical_ι Q.isCompl_parabolic_oppositeRadical Q.projection
        (1 : U 𝔤) z
  rw [map_add ι, map_add, hy, hz, add_zero, map_add,
    Q.ambientLeviProjection_parabolic, Q.ambientLeviProjection_oppositeRadical, add_zero]

/-- The ambient Levi projection intertwines the two adjoint coactions of
the compact Levi. -/
theorem ambientLeviProjection_rational (hB : AlgebraicPointsSeparate B) :
    (Q.ambientLeviProjection.rTensor B).comp Q.ambientPair.adjoint.coact =
      Q.leviPair.adjoint.coact.comp Q.ambientLeviProjection := by
  apply colinear_of_algebraicPoints hB
  intro p x
  obtain ⟨y, z, rfl⟩ := Q.exists_parabolic_add_oppositeRadical x
  let q := atPoint p Q.parabolicPair.adjoint y
  let r := atPoint p Q.oppositeRadicalCoaction z
  have hy : atPoint p Q.ambientPair.adjoint (y : 𝔤) = (q : 𝔤) :=
    atPoint_natural p Q.q.incl.toLinearMap Q.parabolic_adjoint y
  have hz : atPoint p Q.ambientPair.adjoint (z : 𝔤) = (r : 𝔤) :=
    atPoint_natural p Q.oppositeRadical.incl.toLinearMap Q.oppositeRadical_adjoint z
  rw [map_add, map_add, map_add, hy, hz, Q.ambientLeviProjection_parabolic,
    Q.ambientLeviProjection_oppositeRadical, Q.ambientLeviProjection_parabolic,
    Q.ambientLeviProjection_oppositeRadical, add_zero, add_zero]
  exact (atPoint_natural p Q.projection.toLinearMap Q.projection_rational y).symm

end ClassicalFPP.ProperThetaStableParabolic
