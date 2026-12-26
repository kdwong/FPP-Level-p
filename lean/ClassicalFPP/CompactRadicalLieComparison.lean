import ClassicalFPP.CompactRadicalKillingDuality
import ClassicalFPP.TensorColinearFactor

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "M" => Q.u.comap P.k.incl
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cM" => Q.compactPositiveRadicalCoaction hC hB
local notation "cK" => GKCoordinates.adjoint (PairCoordinates.toGKCoordinates (Q.compactLieAtLeviGroup hC))

/-- The compact nilradical inside the nilradical and its realization inside
the compact Lie algebra have the same bracket. -/
def compactPositiveRadicalLieEquiv : N ≃ₗ⁅ℂ⁆ M where
  __ := Q.compactPositiveRadicalSpaceEquiv
  map_lie' {_ _} := rfl

theorem compactPositiveRadicalLieEquiv_inclusion (x : N) :
    P.k.incl ((Q.compactPositiveRadicalLieEquiv x : M) : P.k) =
      Q.u.incl (x : Q.u) := rfl

/-- The identification of the two compact nilradical realizations is
equivariant for the rational compact Levi coactions. -/
theorem compactPositiveRadicalLieEquiv_colinear :
    ((Q.compactPositiveRadicalLieEquiv.toLinearEquiv.toLinearMap).rTensor B).comp (cN).coact =
      (cM).coact.comp Q.compactPositiveRadicalLieEquiv.toLinearEquiv.toLinearMap :=
  rTensor_colinear_of_injective_factor (M).incl.toLinearMap Subtype.val_injective
    Q.compactPositiveRadicalLieEquiv.toLinearEquiv.toLinearMap
    Q.compactRadicalCompactIncl.toLinearMap (cN).coact (cM).coact (cK).coact rfl
    (Q.compactPositiveRadicalCoaction_inclusion hC hB)
    (Q.compactRadicalComodule_inclusion hC hB)

end ClassicalFPP.ProperThetaStableParabolic
