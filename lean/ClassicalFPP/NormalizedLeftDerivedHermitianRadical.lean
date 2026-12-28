import ClassicalFPP.NormalizedRightHermitianComparison
import ClassicalFPP.PairKernels
import ClassicalFPP.PairHermitianComparisonImage

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open scoped ComplexConjugate
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hreal : P.AdjointDefinedOverReal)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γI" => Q.ambientPairConjugation hreal
local notation "γZ" => Q.leviPairConjugation hreal
local notation "Ih" => restrictedHermitianDual I γI hB Q.ambient_preservesBracket
local notation "Wh[" W "]" => restrictedHermitianDual W γP hC P.preservesBracket
local notation "ev[" W "]" => restrictedHermitianEvaluation W γP hC P.preservesBracket
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "j₀" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (Representations.action (Q.normalizedLevi Z)) Q.oppositeLeviProjection)
local notation "formMap[" X "," γ "," h "," c "," b "]" =>
  formToRestrictedHermitianDual X γ h c (InvariantHermitianForm.toForm b)
    (InvariantHermitianForm.lieInvariant b) (InvariantHermitianForm.compactInvariant b)
local notation "Zh" => restrictedHermitianDual Z γZ hB Q.levi_preservesBracket

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4500 in
set_option backward.isDefEq.respectTransparency false in
/-- The transferred form morphism factors through the derived parabolic
comparison and the morphism induced by the Levi form. -/
theorem normalizedLeftDerivedFormMap_factor_of_counit
    (n : ℕ) (b : Z.InvariantHermitianForm γZ)
    (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V),
      H.toForm (j₀ v) x = b.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (W : Representations.{u} P.pairCoordinates) (e : W ≅ (RΓ n).obj I)
    (d : Wh[W] ≅ (RΓ n).obj Ih) :
    let a := e.hom ≫ (RΓ n).map (Q.normalizedOppositeToCoinduced Z)
    let p := e.hom ≫ (RΓ n).map (formMap[I, γI, hB, Q.ambient_preservesBracket, H]) ≫ d.inv
    ∃ j : Wh[W] ≅ (Q.rightCohomologicalInductionFunctor n).obj Zh,
      p ≫ j.hom = a ≫ (Q.rightCohomologicalInductionFunctor n).map
        (formMap[Z, γZ, hB, Q.levi_preservesBracket, b]) := by
  obtain ⟨J, hJ⟩ :=
    Q.exists_normalizedRightHermitianComparison_in_degree_of_counit hreal hB Z b H hcoeff n
  intro a p
  refine ⟨d ≪≫ (RΓ n).mapIso J, ?_⟩
  change (e.hom ≫ (RΓ n).map (formMap[I, γI, hB, Q.ambient_preservesBracket, H]) ≫ d.inv) ≫
      (d.hom ≫ (RΓ n).map J.hom) = (e.hom ≫ (RΓ n).map
        (Q.normalizedOppositeToCoinduced Z)) ≫ (Q.rightCohomologicalInductionFunctor n).map
          (formMap[Z, γZ, hB, Q.levi_preservesBracket, b])
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hJ]
  rfl

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4500 in
set_option backward.isDefEq.respectTransparency false in
/-- When the Levi form identifies the inducing module with its Hermitian
dual, the right radical of the transferred pairing is the kernel of the
derived parabolic comparison. The comparison may have a nonzero kernel. -/
theorem normalizedLeftDerivedPairing_rightRadical_of_counit
    (n : ℕ) (b : Z.InvariantHermitianForm γZ)
    [IsIso (formMap[Z, γZ, hB, Q.levi_preservesBracket, b])]
    (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V),
      H.toForm (j₀ v) x = b.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (W : Representations.{u} P.pairCoordinates) (e : W ≅ (RΓ n).obj I)
    (d : Wh[W] ≅ (RΓ n).obj Ih) :
    let a := e.hom ≫ (RΓ n).map (Q.normalizedOppositeToCoinduced Z)
    let p := e.hom ≫ (RΓ n).map (formMap[I, γI, hB, Q.ambient_preservesBracket, H]) ≫ d.inv
    ∀ x : W.V, (∀ y : W.V, ev[W] (linearMap p x) y = 0) ↔ linearMap a x = 0 := by
  obtain ⟨j, hcomp⟩ :=
    Q.normalizedLeftDerivedFormMap_factor_of_counit hreal hC hB Z n b H hcoeff W e d
  intro a p x
  let g := (Q.rightCohomologicalInductionFunctor n).map
    (formMap[Z, γZ, hB, Q.levi_preservesBracket, b])
  have hx : linearMap j.hom (linearMap p x) = linearMap g (linearMap a x) := by
    exact LinearMap.congr_fun (congrArg linearMap hcomp) x
  constructor
  · intro h
    have hz : linearMap p x = 0 := by
      apply restrictedHermitianEvaluation_injective W γP hC P.preservesBracket
      ext y
      simpa only [map_zero, LinearMap.zero_apply] using h y
    rw [hz, map_zero] at hx
    apply injective_of_mono g
    rw [map_zero]
    exact hx.symm
  · intro h y
    rw [h, map_zero] at hx
    have hz : linearMap p x = 0 := injective_of_mono j.hom (by
      rw [map_zero]
      exact hx)
    simp only [hz, map_zero, LinearMap.zero_apply]

/-- The normalized left-derived pairing induces one invariant Hermitian
form on the image of the parabolic comparison when it retains the
multiplicities of a family of compact generators. The form retains the
values of the signed pairing wherever that pairing is Hermitian. -/
theorem exists_normalizedLeftDerivedImageForm_of_compactGenerators
    (n : ℕ) (b : Z.InvariantHermitianForm γZ)
    (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V),
      H.toForm (j₀ v) x = b.toForm v (Q.comparisonCounit (Q.normalizedLevi Z) x))
    (W : Representations.{u} P.pairCoordinates) (e : W ≅ (RΓ n).obj I)
    (d : Wh[W] ≅ (RΓ n).obj Ih)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (s : ℂ) :
    let a := e.hom ≫ (RΓ n).map (Q.normalizedOppositeToCoinduced Z)
    let p := e.hom ≫ (RΓ n).map (H.toDualMorphism hB Q.ambient_preservesBracket) ≫ d.inv
    let f := s • p
    P.ComparisonGeneratedByCompactTypes hreal hC a →
      ∃ J : (intertwinerImage a).InvariantHermitianForm γP,
        ∀ v w : W.V, conj (ev[W] (linearMap f v) w) = ev[W] (linearMap f w) v →
          J.toForm (linearMap (intertwinerToImage a) v) (linearMap (intertwinerToImage a) w) =
            ev[W] (linearMap f w) v := by
  intro a p f hgen
  obtain ⟨J, hJ⟩ :=
    Q.normalizedLeftDerivedFormMap_factor_of_counit hreal hC hB Z n b H hcoeff W e d
  let g := (Q.rightCohomologicalInductionFunctor n).map
    (b.toDualMorphism hB Q.levi_preservesBracket)
  have hfactor : p ≫ J.hom = a ≫ g := hJ
  have hzero (x : W.V) (hx : linearMap a x = 0) : linearMap p x = 0 := by
    apply injective_of_mono J.hom
    have he := LinearMap.congr_fun (congrArg linearMap hfactor) x
    change linearMap J.hom (linearMap p x) = linearMap g (linearMap a x) at he
    rw [he, hx]
    exact (linearMap g).map_zero.trans (linearMap J.hom).map_zero.symm
  apply P.exists_hermitianForm_on_image_of_compactGenerators hreal hC hred a f _ hgen
  intro x hx
  change linearMap (s • p) x = 0
  rw [linearMap_smul, LinearMap.smul_apply, hzero x hx, smul_zero]

end ClassicalFPP.ProperThetaStableParabolic
