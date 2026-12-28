import ClassicalFPP.CompletedRestrictionDualIso
import ClassicalFPP.NormalizedRightHermitianComparison
import ClassicalFPP.GoodRangeUnitaryReflection

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hreal : P.AdjointDefinedOverReal)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

private abbrev normalizedBernsteinInDegree (n : ℕ) :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket n

local notation "BΓ" => normalizedBernsteinInDegree Q D hD hDfin S hS hSfin
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γA" => Q.ambientPairConjugation hreal
local notation "γL" => Q.leviPairConjugation hreal
local notation "HP" => restrictedHermitianDualFunctor (γP) hC P.preservesBracket
local notation "a" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "b" => CompactHecke.localUnit S hS (Singleton.singleton j₀)

include i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted Hermitian dual of normalized left induction is normalized
right induction of the restricted Hermitian dual of the inducing module. -/
theorem exists_normalizedLeftDerivedHermitianDualIso
    (n : ℕ) (Z : Representations.{u} Q.leviPair) :
    Nonempty (restrictedHermitianDual ((BΓ n).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))
        (γP) hC P.preservesBracket ≅
      Q.rightCohomologicalInduction n (restrictedHermitianDual Z (γL) hB Q.levi_preservesBracket)) := by
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let J := ProjectiveResolution.of I
  have hLie (x : ℂ ⊗[ℝ] g₀) : (γP).lie x = (γA).lie x := rfl
  have hCoord (x : ℂ ⊗[ℝ] A₀) :
      Q.compactPairRestriction.coordinate ((γP).coordinate.equiv x) =
        (γA).coordinate.equiv (Q.compactPairRestriction.coordinate x) :=
    (Q.compactLeviCoordinateConjugation_apply hreal x).symm
  let d := bernsteinDerivedHermitianDualIso D hD hDfin S hS hSfin
    Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket hC hB
    (γP) (γA) hLie hCoord
    (a) (CompactHecke.integralAtTrivial_left D hD i₀ h₀) (CompactHecke.integralAtTrivial_one D hD i₀ h₀)
    (b) (CompactHecke.integralAtTrivial_left S hS j₀ hj₀) (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
    I J n
  obtain ⟨c, _⟩ := Q.exists_oppositeHermitianDual_normalizedCoinducedIso hreal hB Z
  exact ⟨d ≪≫ (RΓ n).mapIso c⟩

include i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of left and right derived induction yields Hermitian
duality for normalized cohomological induction when the normalized
parabolic comparison is an isomorphism in the selected degree. -/
theorem exists_rightCohomologicalInductionHermitianDualIso_of_comparison
    (n : ℕ) (e : (BΓ n) ≅ (RΓ n))
    (Z : Representations.{u} Q.leviPair)
    [IsIso ((RΓ n).map (Q.normalizedOppositeToCoinduced Z))] :
    Nonempty (restrictedHermitianDual (Q.rightCohomologicalInduction n Z) (γP) hC P.preservesBracket ≅
      Q.rightCohomologicalInduction n (restrictedHermitianDual Z (γL) hB Q.levi_preservesBracket)) := by
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let t : (BΓ n).obj I ≅ Q.rightCohomologicalInduction n Z :=
    e.app I ≪≫ asIso ((RΓ n).map (Q.normalizedOppositeToCoinduced Z))
  obtain ⟨d⟩ := Q.exists_normalizedLeftDerivedHermitianDualIso hreal
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ n Z
  exact ⟨(HP).mapIso t.op ≪≫ d⟩

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under normalized derived Hermitian duality, the ambient induced pairing
represents the map obtained by applying right induction to the Levi pairing. -/
theorem exists_normalizedRightInducedPairing_factorization
    (n : ℕ) (E : (BΓ n) ≅ (RΓ n)) (Z : Representations.{u} Q.leviPair)
    (B₀ : Z.InvariantHermitianForm (γL))
    [IsIso ((RΓ n).map (Q.normalizedOppositeToCoinduced Z))] :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let Idual := restrictedHermitianDual I (γA) hB Q.ambient_preservesBracket
    let Zdual := restrictedHermitianDual Z (γL) hB Q.levi_preservesBracket
    ∃ (H : I.InvariantHermitianForm (γA))
      (J : Idual ≅ Q.normalizedCoinduced.{u, u, u} Zdual),
      ∀ d : (HP).obj (Opposite.op ((BΓ n).obj I)) ≅ (RΓ n).obj Idual,
        let t : (BΓ n).obj I ≅ Q.rightCohomologicalInduction n Z :=
          E.app I ≪≫ asIso ((RΓ n).map (Q.normalizedOppositeToCoinduced Z))
        let f := formToRestrictedHermitianDual I (γA) hB Q.ambient_preservesBracket
          H.toForm H.lieInvariant H.compactInvariant
        let bZ := formToRestrictedHermitianDual Z (γL) hB Q.levi_preservesBracket
          B₀.toForm B₀.lieInvariant B₀.compactInvariant
        let p := t.inv ≫ E.hom.app I ≫ (RΓ n).map f ≫ d.inv ≫ (HP).map t.inv.op
        let e := (HP).mapIso t.op ≪≫ d ≪≫ (RΓ n).mapIso J
        p ≫ e.hom = (Q.rightCohomologicalInductionFunctor n).map bZ := by
  intro I Idual Zdual
  obtain ⟨H, J, hJ⟩ := Q.exists_normalizedRightHermitianComparison_in_degree hreal hB Z B₀ n
  refine ⟨H, J, ?_⟩
  intro d t f bZ p e
  have hdual : (HP).map t.inv.op ≫ (HP).map t.hom.op = 𝟙 _ := by
    rw [← (HP).map_comp, ← op_comp, Iso.hom_inv_id, op_id, (HP).map_id]
  change (t.inv ≫ E.hom.app I ≫ (RΓ n).map f ≫ d.inv ≫ (HP).map t.inv.op) ≫
    ((HP).map t.hom.op ≫ d.hom ≫ (RΓ n).map J.hom) = _
  change (RΓ n).map f ≫ (RΓ n).map J.hom = (RΓ n).map (Q.normalizedOppositeToCoinduced Z) ≫
    (Q.rightCohomologicalInductionFunctor n).map bZ at hJ
  have ht : t.inv ≫ E.hom.app I ≫ (RΓ n).map (Q.normalizedOppositeToCoinduced Z) = 𝟙 _ :=
    t.inv_hom_id
  simp only [Category.assoc]
  rw [(reassoc_of% hdual), Iso.inv_hom_id_assoc]
  show t.inv ≫ E.hom.app I ≫ ((RΓ n).map f ≫ (RΓ n).map J.hom) = _
  calc
    _ = t.inv ≫ E.hom.app I ≫
        ((RΓ n).map (Q.normalizedOppositeToCoinduced Z) ≫
          (Q.rightCohomologicalInductionFunctor n).map bZ) :=
      congrArg (fun k ↦ t.inv ≫ E.hom.app I ≫ k) hJ
    _ = _ := (reassoc_of% ht) ((Q.rightCohomologicalInductionFunctor n).map bZ)

end ClassicalFPP.ProperThetaStableParabolic
