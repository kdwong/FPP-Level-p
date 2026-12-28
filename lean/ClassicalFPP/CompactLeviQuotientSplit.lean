import ClassicalFPP.ComplementaryPairQuotient
import ClassicalFPP.CompactRadicalKillingDuality
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "C" => P.k.comap Q.u.incl
local notation "N" => Q.compactOppositeNilradical
local notation "U" => Q.compactRadicalSubspace
local notation "O" => Q.compactOppositeRadicalSubspace
local notation "H" => Q.compactLeviTangent hC

/-- Addition modulo the actual compact Levi identifies the actual positive and
opposite compact nilradicals with the compact relative quotient. -/
def compactLeviQuotientSplit : ((C) × (N)) ≃ₗ[ℂ] (P.k ⧸ (H).toSubmodule) := by
  have hc : IsCompl (H).toSubmodule ((U) ⊔ (O)) := by
    rw [Q.compactLeviTangent_toSubmodule hC]
    exact Q.compactLeviRadicalDecomposition.2
  exact (LinearEquiv.prodCongr Q.compactPositiveRadicalSpaceEquiv
    Q.compactOppositeNilradicalSpaceEquiv).trans
      (complementaryPairQuotientEquiv (H).toSubmodule (U) (O)
        Q.compactLeviRadicalDecomposition.1 hc)

@[simp] theorem compactLeviQuotientSplit_apply (x : C) (y : N) :
    Q.compactLeviQuotientSplit hC (x, y) = (H).toSubmodule.mkQ
      (Q.compactRadicalCompactIncl x + (y.val.val : P.k)) := rfl

private def rawCompactRadicalConjugation : (O) ≃ₛₗ[starRingEnd ℂ] (U) where
  toFun x := ⟨P.compactLieConjugation x.val, Q.conjugation_mem_radical x.property⟩
  invFun x := ⟨P.compactLieConjugation x.val, Q.conjugation_mem_oppositeRadical x.property⟩
  left_inv x := Subtype.ext (Subtype.ext (complexificationConjugation_involutive g₀ x))
  right_inv x := Subtype.ext (Subtype.ext (complexificationConjugation_involutive g₀ x))
  map_add' x y := Subtype.ext (P.compactLieConjugation.map_add x.val y.val)
  map_smul' a x := Subtype.ext (P.compactLieConjugation.map_smulₛₗ a x.val)

/-- Actual real conjugation exchanges the actual compact opposite and positive nilradicals. -/
def compactOppositeToPositiveConjugation : (N) ≃ₛₗ[starRingEnd ℂ] (C) :=
  Q.compactOppositeNilradicalSpaceEquiv.trans
    (Q.rawCompactRadicalConjugation.trans Q.compactPositiveRadicalSpaceEquiv.symm)

@[simp] theorem compactOppositeToPositiveConjugation_apply (x : N) :
    (Q.compactOppositeToPositiveConjugation x : 𝔤) = complexificationConjugation g₀ (x : 𝔤) := rfl

end ClassicalFPP.ProperThetaStableParabolic
