import ClassicalFPP.CompactLeviOppositeVolume

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "C" => P.k.comap Q.u.incl
local notation "jC" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inl ℂ (C) (N))

/-- The positive nilradical inclusion is the positive summand of the actual
compact relative quotient decomposition. -/
theorem compactPositiveNilradical_quotient_inclusion :
    (H).toSubmodule.mkQ.comp Q.compactRadicalCompactIncl.toLinearMap = (jC) := by
  ext x
  change (H).toSubmodule.mkQ (Q.compactRadicalCompactIncl x) = Q.compactLeviQuotientSplit hC (x, 0)
  simp [compactLeviQuotientSplit_apply]

/-- Conjugating the actual opposite inclusion gives precisely the positive
summand used by the corrected determinant contraction. -/
theorem compactOppositeNilradical_quotient_conjugation (x : N) :
    (H).toSubmodule.mkQ (P.compactLieConjugation (x.val.val : P.k)) =
      (jC) (Q.compactOppositeToPositiveConjugation x) := by
  have hx : Q.compactRadicalCompactIncl (Q.compactOppositeToPositiveConjugation x) =
      P.compactLieConjugation (x.val.val : P.k) := by
    apply Subtype.ext
    exact Q.compactOppositeToPositiveConjugation_apply x
  exact (congrArg (H).toSubmodule.mkQ hx.symm).trans
    (LinearMap.congr_fun (Q.compactPositiveNilradical_quotient_inclusion hC)
      (Q.compactOppositeToPositiveConjugation x))

/-- These are the exact conjugated Lie arguments in the existing relative
Hermitian transpose formula, with the actual pair conjugation. -/
theorem compactOppositeNilradical_quotient_pairConjugation_args
    (hreal : P.AdjointDefinedOverReal) (n : ℕ) (v : Fin n → N) :
    (fun i ↦ (H).toSubmodule.mkQ
      ((Q.compactLieAtLeviGroupConjugation hC hreal).lie ((v i).val.val : P.k))) =
      (jC) ∘ Q.compactOppositeToPositiveConjugation ∘ v := by
  funext i
  exact Q.compactOppositeNilradical_quotient_conjugation hC (v i)

end ClassicalFPP.ProperThetaStableParabolic
