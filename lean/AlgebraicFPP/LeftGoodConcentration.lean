import AlgebraicFPP.LeftComplementary
import AlgebraicFPP.LeftWeaklyGoodKernel
import AlgebraicFPP.LeftRealization
import ClassicalFPP.LeftCohomologicalVanishing
import ClassicalFPP.RightCohomologicalVanishing

/-! Concentration of normalized cohomological induction in the weakly good range. -/

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

open CategoryTheory.Limits

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

include hC hB i₀ h₀ j₀ hj₀ in
set_option backward.isDefEq.respectTransparency false in
/-- In the weakly good range, comparison of the ordinary coefficients
and relative duality identify the vanishing assertions in complementary
degrees for the two normalized functors. -/
theorem normalized_complementary_isZero_iff_of_character
    (Z : Representations.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (j k : ℕ) (hjk : j + k = 2 * Q.degree) :
    IsZero (Q.leftCohomologicalInduction D hD hDfin S hS hSfin j Z) ↔
      IsZero (Q.rightCohomologicalInduction k Z) := by
  let X := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let G := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap k
  let f := Q.normalizedOppositeToCoinduced Z
  letI : IsIso f := Q.normalizedOppositeToCoinduced_isIso_of_character Z hC lam hgood hχ
  let e : G.obj X ≅ Q.rightCohomologicalInduction k Z := G.mapIso (asIso f)
  have h := Q.bernsteinZuckerman_complementary_isZero_iff D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ X j k hjk
  exact h.trans ⟨fun hz ↦ hz.of_iso e.symm, fun hz ↦ hz.of_iso e⟩

include hC hB i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 1300000 in
/-- With finite compact multiplicities and a weakly good infinitesimal
character, both normalized induction functors vanish outside the middle
degree. Finite generation and irreducibility are unnecessary. -/
theorem normalized_induction_concentrated_of_finiteMultiplicity
    (hreal : P.AdjointDefinedOverReal)
    (Z : Representations.{u} Q.leviPair)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := Z.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U Z.V))
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (n : ℕ) (hn : n ≠ Q.degree) :
    IsZero (Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z) ∧
      IsZero (Q.rightCohomologicalInduction n Z) := by
  have hleft := Q.leftCohomologicalInduction_isZero_above_degree
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z
  have hright := Q.rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity
    hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z hfin
  rcases lt_or_gt_of_ne hn with h | h
  · let k := 2 * Q.degree - n
    have hk : Q.degree < k := by
      dsimp only [k]
      omega
    have hnk : n + k = 2 * Q.degree := by
      dsimp only [k]
      omega
    have cmp := Q.normalized_complementary_isZero_iff_of_character
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z lam hgood hχ
    exact ⟨(cmp n k hnk).mpr (hright k hk),
      (cmp k n ((Nat.add_comm k n).trans hnk)).mp (hleft k hk)⟩
  · exact ⟨hleft n h, hright n h⟩

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.ABPTV

open CategoryTheory.Limits LieAlgebra Langlands.HarishChandra

set_option autoImplicit false

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "Eₐ" => ambientBlocks ha P
local notation "Eₗ" => leviBlocks Q hb

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both normalized derived induction functors of a weakly good
Harish-Chandra module vanish away from the middle degree. The real structure
on the adjoint action is used for upper vanishing of right induction. -/
theorem weaklyGood_induction_concentrated_of_character (hreal : P.AdjointDefinedOverReal)
    (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h)
    (hχ : letI := restrictedPresentation Q hb
          Q.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hw : ∀ β, 0 ≤ Q.shiftedPairing ξ β) (n : ℕ) (hn : n ≠ Q.degree) :
    IsZero ((leftInduction Q ha hb n).obj Z.obj) ∧
      IsZero ((rightInduction Q ha hb n).obj Z.obj) := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (Eₐ).decidable
  letI := (Eₗ).decidable
  let hC := (ambientPresentation P ha).separates
  let hB := (restrictedPresentation Q hb).separates
  let V : Representations.{0} Q.leviPair := Z.obj
  have hZ : V.IsHarishChandra := Z.obj.isHC_iff.mp Z.property
  have hfin (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) : letI := c; letI := V.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U V.V) :=
    V.finite_compactHom hZ U c
  obtain ⟨hl, hr⟩ := Q.normalized_induction_concentrated_of_finiteMultiplicity
    (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite
    hC hB (Eₐ).trivial (Eₐ).trivial_eq (Eₗ).trivial (Eₗ).trivial_eq
    hreal Z.obj hfin ξ hw hχ n hn
  exact ⟨hl.of_iso ((leftInductionIdentity Q ha hb n).app Z.obj).symm,
    hr.of_iso (rightInductionIso Q ha hb n Z.obj).symm⟩

end ClassicalFPP.ABPTV
