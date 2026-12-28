import ClassicalFPP.CompactParabolicCochains
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.RelativePairCochainKernel

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "L" => Q.q.comap P.k.incl
local notation "N" => P.k.comap Q.u.incl

/-- The positive nilradical component of the compact parabolic, given by its Levi retraction. -/
def compactParabolicRadicalPart : L →ₗ[ℂ] N := by
  let k : L →ₗ[ℂ] P.k := (L).incl.toLinearMap -
    ((Q.l.comap P.k.incl).incl.toLinearMap.comp Q.compactParabolicProjection.toLinearMap)
  refine
    { toFun := fun x ↦ ⟨⟨(k x : ℂ ⊗[ℝ] g₀), ?_⟩, (k x).property⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : P.k ↦ (z : ℂ ⊗[ℝ] g₀)) (k.map_add x y)))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : P.k ↦ (z : ℂ ⊗[ℝ] g₀)) (k.map_smul c x))) }
  let y := compactIntersectionIncl (P := P) Q.q x
  let z : Q.q := y - LieSubalgebra.inclusion Q.levi_le_parabolic (Q.projection y)
  change (z : ℂ ⊗[ℝ] g₀) ∈ Q.u
  apply (Q.projection_kernel z).mp
  change Q.projection (y - LieSubalgebra.inclusion Q.levi_le_parabolic (Q.projection y)) = 0
  rw [map_sub, Q.projection_levis, sub_self]

/-- Subtracting the nilradical component leaves an argument in the actual compact Levi tangent algebra. -/
theorem compactParabolic_sub_radicalPart_mem_tangent
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (x : L) :
    (x : P.k) - (Q.compactRadicalInParabolic (Q.compactParabolicRadicalPart x) : P.k) ∈
      Q.compactLeviTangent hC := by
  change (x : P.k) - ((x : P.k) - (Q.compactParabolicProjection x : P.k)) ∈
    Q.compactLeviTangent hC
  rw [sub_sub_cancel]
  change (Q.compactParabolicProjection x : P.k) ∈ (Q.compactLeviTangent hC).toSubmodule
  rw [Q.compactLeviTangent_toSubmodule hC]
  exact (Q.compactParabolicProjection x).property

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "H" => Q.compactLeviTangent hC
local notation "C" => relativePairCochains H (Q.compactLieAtLeviGroup hC)
  (Q.compactLeviTangentPair hC hB) (Q.compactLieAtLeviGroup_preservesBracket hC)
  (Q.compactLeviTangentPair_adjoint hC hB) hB (Q.compactLeviTangentPair_inclusion hC hB)
  (Q.compactLieAtLeviGroup_adjoint_differential hC) Y
local notation "F" => relativePairCochainFiltration H (Q.compactLieAtLeviGroup hC)
  (Q.compactLeviTangentPair hC hB) (Q.compactLieAtLeviGroup_preservesBracket hC)
  (Q.compactLeviTangentPair_adjoint hC hB) hB (Q.compactLeviTangentPair_inclusion hC hB)
  (Q.compactLieAtLeviGroup_adjoint_differential hC) Y (L)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On compact relative cochains, nilradical mixed restriction has exactly the next filtration term as kernel. -/
theorem compactRelativeCochain_mem_next_filtration_iff
    (s : (P.k ⧸ (L).toSubmodule) →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    {a c : ℕ} (f : C (a + c)) (hf : f ∈ F (a + c) c) :
    f ∈ F (a + c) (c + 1) ↔
      mixedCochainRestriction ((L).incl.comp Q.compactRadicalInParabolic).toLinearMap
        s a c f.val = 0 :=
  relativePairCochain_mem_next_filtration_iff H (Q.compactLieAtLeviGroup hC)
    (Q.compactLeviTangentPair hC hB) (Q.compactLieAtLeviGroup_preservesBracket hC)
    (Q.compactLeviTangentPair_adjoint hC hB) hB (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLieAtLeviGroup_adjoint_differential hC) Y (L)
    Q.compactRadicalInParabolic.toLinearMap Q.compactParabolicRadicalPart
    (Q.compactParabolic_sub_radicalPart_mem_tangent hC) s hs f hf

end ClassicalFPP.ProperThetaStableParabolic
