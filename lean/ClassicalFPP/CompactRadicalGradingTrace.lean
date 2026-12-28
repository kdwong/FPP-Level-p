import ClassicalFPP.BottomLayerGradingScalar
import ClassicalFPP.ParabolicDeterminantDifferential
import ClassicalFPP.NoncompactRadicalCoaction
import Mathlib.LinearAlgebra.Trace

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "U" => P.k.comap Q.u.incl
local notation "V" => Q.noncompactRadicalSubspace

/-- The trace of the infinitesimal action on the compact summand of the
parabolic nilradical. -/
def compactRadicalTrace (t : AlgebraicGroupLieAlgebra ℂ B) : ℂ :=
  letI := Q.compactRadicalComodule hC hB
  LinearMap.trace ℂ U (RationalComodule.lieAction (B := B) U t)

/-- The trace on the parabolic nilradical is the sum of the traces on its
compact and noncompact summands. -/
theorem determinantTrace_eq_compactRadicalTrace_add (t : AlgebraicGroupLieAlgebra ℂ B) :
    letI := Q.noncompactRadicalCoaction hC hB
    Q.determinantTrace (Q.leviPair.inclusion t) =
      Q.compactRadicalTrace hC hB t +
        LinearMap.trace ℂ V (RationalComodule.lieAction (B := B) V t) := by
  let _ := Q.radicalCoaction
  let _ := Q.compactRadicalComodule hC hB
  let _ := Q.noncompactRadicalCoaction hC hB
  let E := Q.radicalCartanEquiv
  let A := coactComponent (tangentFunctional B t) (M := Q.u)
  let A₁ := coactComponent (tangentFunctional B t) (M := U)
  let A₂ := coactComponent (tangentFunctional B t) (M := V)
  let j₁ : Hom ℂ B U Q.u := ⟨(U).incl.toLinearMap, Q.compactRadicalComodule_radical_inclusion hC hB⟩
  let j₂ : Hom ℂ B V Q.u := ⟨(V).subtype, Q.noncompactRadicalCoaction_inclusion hC hB⟩
  have he : E.conj (LinearMap.prodMap A₁ A₂) = A := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := E.surjective z
    change E ((LinearMap.prodMap A₁ A₂) (E.symm (E (x, y)))) = A (E (x, y))
    rw [E.symm_apply_apply]
    change j₁ (A₁ x) + j₂ (A₂ y) = A (j₁ x + j₂ y)
    rw [map_add]
    exact congrArg₂ (· + ·) (differential_natural t j₁ x).symm (differential_natural t j₂ y).symm
  have ht : Q.parabolicPair.inclusion t =
      LieSubalgebra.inclusion Q.levi_le_parabolic (Q.leviPair.inclusion t) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (Q.parabolic_inclusion.trans Q.levi_inclusion.symm) t
  change LinearMap.trace ℂ Q.u
      (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic (Q.leviPair.inclusion t))) =
    LinearMap.trace ℂ U A₁ + LinearMap.trace ℂ V A₂
  rw [← ht, ← Q.coactComponent_tangent_radical]
  change LinearMap.trace ℂ Q.u A = _
  rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.BottomLayerCartan

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- At the parabolic grading element, the two determinant shifts differ by
the trace on the compact radical. -/
theorem determinantTrace_eq_compactRadicalTrace_add_noncompactShift :
    Q.determinantTrace Q.gradingInLevi =
      Q.compactRadicalTrace C.ambientPoints C.leviPoints (C.tangent C.compactGrading) +
        C.noncompactShift C.compactGrading := by
  rw [← C.levi_inclusion_tangent_compactGrading]
  exact Q.determinantTrace_eq_compactRadicalTrace_add C.ambientPoints C.leviPoints _

end ClassicalFPP.BottomLayerCartan
