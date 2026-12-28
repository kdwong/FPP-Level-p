import ClassicalFPP.NormalizedOppositeHermitianFactorization
import ClassicalFPP.NormalizedLeviHermitianDual
import ClassicalFPP.NormalizedInductionUnique

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

open Representations

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair L
local notation "γL" => Q.leviPairConjugation hP
local notation "γI" => Q.ambientPairConjugation hP
local notation "Zh" => restrictedHermitianDual Z γL hB Q.levi_preservesBracket
local notation "Lh" => restrictedHermitianDual L γL hB Q.levi_preservesBracket
local notation "Ih" => restrictedHermitianDual I γI hB Q.ambient_preservesBracket
local notation "θ" => Q.normalizedLeviHermitianDualIso hP hB Z
local notation "eH" => Q.rationalHermitianCounit hP hB L
local notation "εh" => Q.normalizedCoinductionCounit Zh
local notation "q" => Q.comparisonCounit L
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (Representations.action (L)) Q.oppositeLeviProjection)

private abbrev normalizedCoinducedHermitianCoefficient : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Zh

local notation "Ch" => normalizedCoinducedHermitianCoefficient Q hP hB Z

private def inflateParabolicIso {U V : Representations.{u} Q.leviPair} (e : U ≅ V) :
    {E : Q.inflateParabolic U ≅ Q.inflateParabolic V //
      linearMap E.hom = linearMap (X := U) (Y := V) e.hom} := by
  let f := linearMap e.hom
  let k : (Q.inflateParabolic U).V →ₗ[ℂ] (Q.inflateParabolic V).V := f
  have hf := morphism_intertwines e.hom
  have hk : (Q.inflateParabolic U).Intertwines (Q.inflateParabolic V) k := by
    refine ⟨fun x v ↦ hf.1 (Q.projection x) v, ?_⟩
    unfold inflateParabolic
    rw [inflate_coact, inflate_coact]
    exact hf.2
  have hb : Function.Bijective k := (forgetLinear.mapIso e).toLinearEquiv.bijective
  exact ⟨isoOfBijective (ofMap k hk) hb, rfl⟩

set_option maxHeartbeats 800000 in
/-- The opposite Hermitian dual is the normalized coinduction of the original
Levi dual, with its counit transported by the determinant-twist isomorphism. -/
theorem exists_oppositeHermitianDual_normalizedCoinducedIso :
    ∃ J : Ih ≅ Ch, (εh).comp (linearMap J.hom) = (linearMap (θ).inv).comp eH := by
  obtain ⟨E, hE⟩ := Q.inflateParabolicIso (θ).symm
  obtain ⟨J, hJ⟩ := exists_coinduced_iso_with_counit
    (M := Ih) (M' := Ch) (Z := Q.inflateParabolic Lh) (Z' := Q.normalizedParabolic Zh) eH εh
    (Q.rationalHermitianCounit_intertwines hP hB L)
    (Q.normalizedCoinductionCounit_intertwines Zh)
    (Q.rationalHermitianCounit_isUniversal hP L hB)
    (Q.normalizedCoinduction_lift Zh) E
  exact ⟨J, hJ.trans (congrArg (fun k : (Lh).V →ₗ[ℂ] (Zh).V ↦ k.comp eH) hE)⟩

local notation "Bmap" "(" b ")" => Q.normalizedLeviFormMap hP hB Z b
local notation "bMap" "(" b ")" => formToRestrictedHermitianDual Z γL hB Q.levi_preservesBracket
  (InvariantHermitianForm.toForm b) (InvariantHermitianForm.lieInvariant b)
  (InvariantHermitianForm.compactInvariant b)
local notation "Hmap" "(" h ")" => formToRestrictedHermitianDual I γI hB Q.ambient_preservesBracket
  (InvariantHermitianForm.toForm h) (InvariantHermitianForm.lieInvariant h)
  (InvariantHermitianForm.compactInvariant h)

set_option maxHeartbeats 850000 in
private theorem normalizedLeviFormMap_dualIso (b : Z.InvariantHermitianForm γL) :
    (linearMap (θ).inv).comp (linearMap (Bmap(b))) = linearMap (bMap(b)) := by
  apply LinearMap.ext
  intro z
  apply restrictedHermitianEvaluation_injective Z γL hB Q.levi_preservesBracket
  apply LinearMap.ext
  intro v
  let w : (Lh).V := linearMap (Bmap(b)) z
  have hw : linearMap (θ).hom (linearMap (θ).inv w) = w := by
    have h := congrArg linearMap (θ).inv_hom_id
    exact LinearMap.congr_fun h w
  change restrictedHermitianEvaluation Z γL hB Q.levi_preservesBracket (linearMap (θ).inv w) v =
    restrictedHermitianEvaluation Z γL hB Q.levi_preservesBracket (linearMap (bMap(b)) z) v
  rw [← Q.normalizedLeviHermitianDualIso_evaluation hP hB Z (linearMap (θ).inv w) v, hw]
  let bn := Q.normalizedLeviInvariantHermitianForm Z hP b
  exact (formToRestrictedHermitianDual_evaluation L γL hB Q.levi_preservesBracket
    bn.toForm bn.lieInvariant bn.compactInvariant v z).trans
    (formToRestrictedHermitianDual_evaluation Z γL hB Q.levi_preservesBracket
      b.toForm b.lieInvariant b.compactInvariant v z).symm

set_option maxHeartbeats 1100000 in
/-- The opposite form corresponds to applying normalized coinduction to the
original Levi form morphism, after the canonical parabolic comparison. -/
theorem exists_normalizedRightHermitianComparison_of_counit
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x)) :
    ∃ J : Ih ≅ Ch,
      Hmap(H) ≫ J.hom =
        Q.normalizedOppositeToCoinduced Z ≫ (Q.normalizedCoinductionFunctor).map (bMap(b)) := by
  obtain ⟨J, hJ⟩ := Q.exists_oppositeHermitianDual_normalizedCoinducedIso hP hB Z
  refine ⟨J, Q.normalizedCoinduction_hom_ext (Z := Zh) ?_⟩
  have hH := Q.normalizedOppositeHermitianMap_counit hP hB Z b H hcoeff
  have hBmap := Q.normalizedLeviFormMap_dualIso hP hB Z b
  apply LinearMap.ext
  intro x
  let y := linearMap (Q.normalizedOppositeToCoinduced Z) x
  let u := linearMap (Hmap(H)) x
  have e₁ := LinearMap.congr_fun hJ u
  have e₂ := congrArg (linearMap (θ).inv) (LinearMap.congr_fun hH x)
  have e₃ := LinearMap.congr_fun hBmap (q x)
  have e₄ := congrArg (linearMap (bMap(b))) (LinearMap.congr_fun
    (Q.normalizedOppositeToCoinduced_counit Z) x).symm
  have e₅ := (LinearMap.congr_fun (Q.normalizedCoinductionFunctor_counit (bMap(b))) y).symm
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

/-- The normalized opposite form induces the right Hermitian comparison. -/
theorem exists_normalizedRightHermitianComparison (b : Z.InvariantHermitianForm γL) :
    ∃ (H : (I).InvariantHermitianForm γI) (J : Ih ≅ Ch),
      Hmap(H) ≫ J.hom =
        Q.normalizedOppositeToCoinduced Z ≫ (Q.normalizedCoinductionFunctor).map (bMap(b)) := by
  obtain ⟨H, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  obtain ⟨J, hJ⟩ := Q.exists_normalizedRightHermitianComparison_of_counit hP hB Z b H hcoeff
  exact ⟨H, J, hJ⟩

local notation "Γ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

set_option maxHeartbeats 700000 in
/-- The counit-normalized form induces the right Hermitian comparison in every degree. -/
theorem exists_normalizedRightHermitianComparison_in_degree_of_counit
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x)) (n : ℕ) :
    ∃ J : Ih ≅ Ch,
      (Γ n).map (Hmap(H)) ≫ (Γ n).map J.hom =
        (Γ n).map (Q.normalizedOppositeToCoinduced Z) ≫
          (Q.rightCohomologicalInductionFunctor n).map (bMap(b)) := by
  obtain ⟨J, h⟩ := Q.exists_normalizedRightHermitianComparison_of_counit hP hB Z b H hcoeff
  refine ⟨J, ?_⟩
  have e₁ := ((Γ n).map_comp (Hmap(H)) J.hom).symm
  have e₂ := congrArg (fun f : I ⟶ Ch ↦ (Γ n).map f) h
  have e₃ := (Γ n).map_comp (Q.normalizedOppositeToCoinduced Z)
    ((Q.normalizedCoinductionFunctor).map (bMap(b)))
  exact e₁.trans (e₂.trans e₃)

/-- In every degree the algebraic Zuckerman functor transports the comparison
to the map of normalized right cohomological induction defined by the Levi form. -/
theorem exists_normalizedRightHermitianComparison_in_degree
    (b : Z.InvariantHermitianForm γL) (n : ℕ) :
    ∃ (H : (I).InvariantHermitianForm γI) (J : Ih ≅ Ch),
      (Γ n).map (Hmap(H)) ≫ (Γ n).map J.hom =
        (Γ n).map (Q.normalizedOppositeToCoinduced Z) ≫
          (Q.rightCohomologicalInductionFunctor n).map (bMap(b)) := by
  obtain ⟨H, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  obtain ⟨J, hJ⟩ :=
    Q.exists_normalizedRightHermitianComparison_in_degree_of_counit hP hB Z b H hcoeff n
  exact ⟨H, J, hJ⟩

end ClassicalFPP.ProperThetaStableParabolic
