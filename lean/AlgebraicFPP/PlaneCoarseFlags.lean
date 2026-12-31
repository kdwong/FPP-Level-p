import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCoarseCharacter
import AlgebraicFPP.PlaneCoarseRestriction

/-! Coarse flags with the same compact Levi at all points of the ray. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (z : Fin r → ℝ)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H z)
local notation "W" => SRV.elementCentralizer (F.H z)


theorem fixes_centre (y : Fin r → ℝ)
    (he : ∀ p q, eigenvalue z p = eigenvalue z q → eigenvalue y p = eigenvalue y q) :
    (compactPair P (u)).adjoint.coact (F.H y) = F.H y ⊗ₜ[ℂ] (1:B) := by
  apply fixed_coaction (P := P) (u) (F.H y) (stabilizer_separates P _)
  exact fun f ↦ F.fixed (x := z) (y := y) (f.comp (u).toAlgHom)
    (stabilizer_point P (F.H z) f) he

theorem levi_coact :
    ((W).incl.toLinearMap.rTensor (B)).comp (splitLevi P (F.H z)).adjoint.coact =
      (compactPair P (u)).adjoint.coact.comp (W).incl.toLinearMap :=
  levi_adjoint P (u) _ (stabilizer_separates P _) (stabilizer_fixes P (F.H z))

variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  [pr : (splitLevi P (F.H z)).Presentation]

include K hP in
theorem outer (y : Fin r → ℝ)
    (he : ∀ p q, eigenvalue z p = eigenvalue z q ↔ eigenvalue y p = eigenvalue y q) :
    ∃ D : NormalizedData P.pairCoordinates (splitLevi P (F.H z)),
      IsFlag P (u) (F.H y) D := by
  let := stabilizerPresentation P _ K hP (F.real z)
  have hc : (W) = SRV.elementCentralizer (F.H y) :=
    le_antisymm ((F.axes z).centralizer_le (F.axes y) F.faithful (fun p q ↦ (he p q).mp))
      ((F.axes y).centralizer_le (F.axes z) F.faithful (fun p q ↦ (he p q).mpr))
  letI : (stablePair P (u) (stabilizer_separates P (F.H z)) (W)
    (tangent_centralizes P _ _ (stabilizer_fixes P (F.H z)))
    (stable_levi P _ _ (stabilizer_fixes P (F.H z)))).Presentation := pr
  exact exists_flag P (u) (stabilizer_separates P _) _ (F.real y) (F.split y)
    (F.fixes_centre z y (fun p q ↦ (he p q).mp)) (W)
    (tangent_centralizes P _ _ (stabilizer_fixes P (F.H z)))
    (stable_levi P _ _ (stabilizer_fixes P (F.H z))) (stabilizer_tangent P _) hc

theorem outer_character {y : Fin r → ℝ}
    {D : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
    (S : IsFlag P (u) (F.H y) D) (k : ℂ) (x : Fin r → ℝ)
    (he : ∀ p q, eigenvalue z p = eigenvalue z q → eigenvalue x p = eigenvalue x q) :
    ∃ χ : PairCharacter D.parabolicData.parabolicPair, χ.value.val = 1 ∧
      ∀ t : D.parabolicData.parabolic, χ.differential t = k * κ (F.H x) t.val := by
  exact S.central_character (F.H x) k
    ((cartan_noncompact_iff_complexTheta_neg _).mpr (F.split x))
    (fun _ h ↦ (F.axes z).centralizer_le (F.axes x) F.faithful he h)
    (F.fixes_centre z x he)

#print axioms outer
#print axioms outer_character
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
