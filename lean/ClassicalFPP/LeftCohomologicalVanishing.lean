import ClassicalFPP.CompactRelativeFreeHomology
import ClassicalFPP.OppositeInducedCompactTensor
import ClassicalFPP.LeftCohomologicalRelativeMultiplicity
import ClassicalFPP.CompactFiniteHom

noncomputable section

open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

include hC hB i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalized left cohomological induction vanishes above the induction degree. -/
theorem leftCohomologicalInduction_isZero_above_degree
    (Z : Representations.{u} Q.leviPair) (n : ℕ) (hn : Q.degree < n) :
    IsZero (Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z) := by
  let R := Representations.restrictLieFunctor P.k.incl
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have h₁ := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  have hR : IsZero (R.obj (Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z)) := by
    apply Representations.isZero_of_finiteCompactHom (P.compactLiePair_full hC)
    intro T _ f
    let e := Q.leftCohomologicalInduction_compactHomIsoRelativeHomology
      D hD hDfin S hS hSfin hC hB i₀ h₀ l hl h₁ T Z n
    have hz := (Q.compactRelativeHomology_isZero_of_free hC hB S hS j₀ hj₀
      (Q.normalizedOppositeCompactMultiplicityCoefficient hC hB Z T)
      (Q.normalizedOppositeCompactMultiplicityCoefficient_free hC hB Z T) n hn).of_iso e
    letI := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim f 0
  have hid := (IsZero.iff_id_eq_zero _).mp hR
  have hlin := congrArg Representations.linearMap hid
  exact (IsZero.iff_id_eq_zero _).mpr (Representations.hom_ext hlin)

end ClassicalFPP.ProperThetaStableParabolic
