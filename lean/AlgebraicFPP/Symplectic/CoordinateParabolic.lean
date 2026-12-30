import AlgebraicFPP.Symplectic.CoordinateSubpair
import ClassicalFPP.PairHeckeRestriction

/-! Isomorphisms preserving a pair of theta-stable parabolics. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

/-- Coordinate changes preserving the Lie and compact inclusions,
the nilradical, the Levi subalgebra and the compact restriction. -/
structure ParabolicCoordinates
    (R : ProperThetaStableParabolic P I) (U : ProperThetaStableParabolic S J) where
  group : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)
  subgroup : I ≃ₐc[ℂ] J
  lie : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)
  levi : U.l ≃ₗ⁅ℂ⁆ R.l
  parabolic : U.q ≃ₗ⁅ℂ⁆ R.q
  radical : U.u ≃ₗ[ℂ] R.u
  full : Identifies P.pairCoordinates S.pairCoordinates group lie
  square : subgroup.toBialgHom.comp R.restriction = U.restriction.comp group.toBialgHom
  levi_eq : ∀ x : U.l, lie x.val = (levi x).val
  parabolic_eq : ∀ x : U.q, lie x.val = (parabolic x).val
  radical_eq : ∀ x : U.u, lie x.val = (radical x).val

namespace ParabolicCoordinates
variable (d : ParabolicCoordinates R U)

theorem ambient : Identifies R.ambientPair U.ambientPair d.subgroup d.lie :=
  d.full.restricted R.compactPairRestriction U.compactPairRestriction d.subgroup d.square

theorem on_levi : Identifies R.leviPair U.leviPair d.subgroup d.levi :=
  d.ambient.subalgebras
    (OverIdentity.of_coaction _ _ R.l.incl R.levi_inclusion R.levi_adjoint)
    (OverIdentity.of_coaction _ _ U.l.incl U.levi_inclusion U.levi_adjoint)
    Subtype.val_injective d.levi_eq

theorem on_parabolic : Identifies R.parabolicPair U.parabolicPair d.subgroup d.parabolic :=
  d.ambient.subalgebras
    (OverIdentity.of_coaction _ _ R.q.incl R.parabolic_inclusion R.parabolic_adjoint)
    (OverIdentity.of_coaction _ _ U.q.incl U.parabolic_inclusion U.parabolic_adjoint)
    Subtype.val_injective d.parabolic_eq

theorem projection (x : U.q) :
    d.levi (U.projection x) = R.projection (d.parabolic x) := by
  let s := LieSubalgebra.inclusion U.levi_le_parabolic
  let t := LieSubalgebra.inclusion R.levi_le_parabolic
  have hu : x - s (U.projection x) ∈ U.projection.ker := by
    change U.projection (x - s (U.projection x)) = 0
    dsimp only [s]
    rw [map_sub,U.projection_levis,sub_self]
  let y : U.u := ⟨(x - s (U.projection x)).val,(U.projection_kernel _).mp hu⟩
  have hr : R.projection (d.parabolic x - t (d.levi (U.projection x))) = 0 := by
    apply (R.projection_kernel _).mpr
    have e : (d.parabolic x - t (d.levi (U.projection x))).val = (d.radical y).val := by
      change (d.parabolic x).val - (d.levi (U.projection x)).val = _
      rw [← d.parabolic_eq,← d.levi_eq,← d.radical_eq,← map_sub]
      rfl
    exact e.symm ▸ (d.radical y).property
  dsimp only [t] at hr
  rw [map_sub,R.projection_levis] at hr
  exact (sub_eq_zero.mp hr).symm

end ParabolicCoordinates
end ClassicalFPP
