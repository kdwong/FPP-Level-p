import ClassicalFPP.CompactParabolicRadicalProjection
import ClassicalFPP.CompactParabolicComodules

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "L" => Q.q.comap P.k.incl
local notation "N" => P.k.comap Q.u.incl

/-- Projection onto the compact parabolic along a chosen quotient section. -/
def compactParabolicSectionProjection (s : (P.k ⧸ (L).toSubmodule) →ₗ[ℂ] P.k)
    (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y) : P.k →ₗ[ℂ] L :=
  (LinearMap.id - s.comp (L).toSubmodule.mkQ).codRestrict (L).toSubmodule (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero (L).toSubmodule).mp
    change (L).toSubmodule.mkQ (x - s ((L).toSubmodule.mkQ x)) = 0
    rw [map_sub, hs, sub_self])

/-- Projection onto the compact nilradical after removing the quotient component. -/
def compactRadicalSectionProjection (s : (P.k ⧸ (L).toSubmodule) →ₗ[ℂ] P.k)
    (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y) : P.k →ₗ[ℂ] N :=
  Q.compactParabolicRadicalPart.comp (Q.compactParabolicSectionProjection s hs)

/-- The chosen projections are complementary and annihilate the compact Levi tangent. -/
theorem compactRadicalSectionProjection_properties
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (s : (P.k ⧸ (L).toSubmodule) →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y) :
    (∀ x : N, Q.compactRadicalSectionProjection s hs (Q.compactRadicalCompactIncl x) = x) ∧
    (∀ y, Q.compactRadicalSectionProjection s hs (s y) = 0) ∧
    (∀ x ∈ Q.compactLeviTangent hC, Q.compactRadicalSectionProjection s hs x = 0) := by
  let p := Q.compactParabolicSectionProjection s hs
  have hval (x : P.k) : (p x : P.k) = x - s ((L).toSubmodule.mkQ x) := rfl
  have hq (x : P.k) (hx : x ∈ L) : (L).toSubmodule.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero (L).toSubmodule).mpr hx
  constructor
  · intro x
    have he : p (Q.compactRadicalCompactIncl x) = Q.compactRadicalInParabolic x := by
      apply Subtype.ext
      have hqi : (L).toSubmodule.mkQ (Q.compactRadicalCompactIncl x) = 0 :=
        hq _ (Q.compactRadicalInParabolic x).property
      rw [hval, hqi, map_zero, sub_zero]
      rfl
    change Q.compactParabolicRadicalPart (p (Q.compactRadicalCompactIncl x)) = x
    rw [he, Q.compactParabolicRadicalPart_inclusion]
  constructor
  · intro y
    have he : p (s y) = 0 := by
      apply Subtype.ext
      rw [hval, hs, sub_self]
      rfl
    change Q.compactParabolicRadicalPart (p (s y)) = 0
    rw [he, map_zero]
  · intro x hx
    change Q.compactParabolicRadicalPart (p x) = 0
    apply Q.compactParabolicRadicalPart_eq_zero_of_tangent hC
    rw [hval, hq x (Q.compactLeviTangent_le_compactParabolic hC hx), map_zero, sub_zero]
    exact hx

end ClassicalFPP.ProperThetaStableParabolic
