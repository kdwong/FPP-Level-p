import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.RationalHermitianForm
import ClassicalFPP.RationalOppositeHermitianAdjunction
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.OppositeComparisonInjectivity

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B)
  (Z : PairModule.{u} Q.leviPair)

open PairModule

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair L
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "γL" => Q.leviPairConjugation hP
local notation "γI" => Q.ambientPairConjugation hP
local notation "Lh" => restrictedHermitianDual L γL hB Q.levi_preservesBracket
local notation "Ih" => restrictedHermitianDual I γI hB Q.ambient_preservesBracket
local notation "evL" => restrictedHermitianEvaluation L γL hB Q.levi_preservesBracket
local notation "eH" => Q.rationalHermitianCounit hP hB L
local notation "q" => Q.comparisonCounit L

/-- The map into the rational Hermitian dual defined by the normalized Levi form. -/
def normalizedLeviFormMap (b : Z.InvariantHermitianForm γL) : L ⟶ Lh :=
  let bL := Q.normalizedLeviInvariantHermitianForm Z hP b
  formToRestrictedHermitianDual L γL hB Q.levi_preservesBracket
    bL.toForm bL.lieInvariant bL.compactInvariant

local notation "Bmap" "(" b ")" => Q.normalizedLeviFormMap hP hB Z b

local notation "Hmap" "(" h ")" => formToRestrictedHermitianDual I γI hB Q.ambient_preservesBracket
  (InvariantHermitianForm.toForm h) (InvariantHermitianForm.lieInvariant h)
  (InvariantHermitianForm.compactInvariant h)

set_option maxHeartbeats 650000 in
/-- The Hermitian counit of the opposite form is the Levi form applied to the
parabolic comparison counit. -/
theorem normalizedOppositeHermitianMap_counit
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x)) :
    (eH).comp (linearMap (Hmap(H))) = (linearMap (Bmap(b))).comp q := by
  apply LinearMap.ext
  intro x
  apply restrictedHermitianEvaluation_injective L γL hB Q.levi_preservesBracket
  apply LinearMap.ext
  intro v
  change evL (eH (linearMap (Hmap(H)) x)) v = evL (linearMap (Bmap(b)) (q x)) v
  calc
    _ = restrictedHermitianEvaluation I γI hB Q.ambient_preservesBracket
        (linearMap (Hmap(H)) x) (j v) :=
      Q.rationalHermitianCounit_evaluation hP hB L _ v
    _ = H.toForm (j v) x :=
      formToRestrictedHermitianDual_evaluation I γI hB Q.ambient_preservesBracket
        H.toForm H.lieInvariant H.compactInvariant (j v) x
    _ = b.toForm v (q x) := hcoeff v x
    _ = _ := by
      let bL := Q.normalizedLeviInvariantHermitianForm Z hP b
      exact (formToRestrictedHermitianDual_evaluation L γL hB Q.levi_preservesBracket
        bL.toForm bL.lieInvariant bL.compactInvariant v (q x)).symm

set_option maxHeartbeats 550000 in
private theorem normalizedLeviHermitianMap_comp_intertwines (b : Z.InvariantHermitianForm γL)
    (Y : PairModule.{u} Q.ambientPair) (e : Y.V →ₗ[ℂ] (L).V)
    (he : IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic L) e) :
    IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic Lh)
      ((linearMap (Bmap(b))).comp e) := by
  let k := linearMap (Bmap(b))
  have hk := morphism_intertwines (Bmap(b))
  refine ⟨fun x y ↦ (congrArg k (he.1 x y)).trans (hk.1 (Q.projection x) (e y)), ?_⟩
  change (Lh).coact.comp (k.comp e) = (TensorProduct.map (k.comp e) LinearMap.id).comp Y.coact
  have hk' : (Lh).coact.comp k = (TensorProduct.map k LinearMap.id).comp (L).coact := hk.2
  have he' : (L).coact.comp e = (TensorProduct.map e LinearMap.id).comp Y.coact := he.2
  rw [← LinearMap.comp_assoc, hk', LinearMap.comp_assoc, he',
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

set_option maxHeartbeats 850000 in
/-- The parabolic comparison followed by coinduction of the Levi form equals
the morphism given by the opposite Hermitian form. -/
theorem exists_normalizedOppositeHermitian_factorization
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x))
    (M : PairModule.{u} Q.ambientPair) (e : M.V →ₗ[ℂ] (L).V)
    (he : IntertwinesRestriction Q.q.incl LinearMap.id M (Q.inflateParabolic L) e)
    (F : (I) ⟶ M) (hF : e.comp (linearMap F) = q) :
    ∃ G : M ⟶ Ih, (eH).comp (linearMap G) = (linearMap (Bmap(b))).comp e ∧ F ≫ G = Hmap(H) := by
  obtain ⟨g, ⟨hg, heg⟩, _⟩ := Q.rationalHermitianCounit_isUniversal hP L hB M _
    (Q.normalizedLeviHermitianMap_comp_intertwines hP hB Z b M e he)
  let G : M ⟶ Ih := ofMap g hg
  refine ⟨G, heg, ?_⟩
  obtain ⟨_, _, hu⟩ := Q.rationalHermitianCounit_isUniversal hP L hB I _
    (Q.normalizedLeviHermitianMap_comp_intertwines hP hB Z b I q (Q.comparisonCounit_intertwines L))
  have heFG : (eH).comp (linearMap (F ≫ G)) = (linearMap (Bmap(b))).comp q := by
    rw [linearMap_comp, ← LinearMap.comp_assoc]
    change ((eH).comp g).comp (linearMap F) = _
    rw [heg, LinearMap.comp_assoc, hF] <;> rfl
  exact hom_ext ((hu _ ⟨morphism_intertwines (F ≫ G), heFG⟩).trans
    (hu _ ⟨morphism_intertwines (Hmap(H)), Q.normalizedOppositeHermitianMap_counit hP hB Z b H hcoeff⟩).symm)


private abbrev normalizedCoinducedObject : PairModule.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z
local notation "C" => normalizedCoinducedObject Q Z
local notation "ε" => Q.normalizedCoinductionCounit Z

private theorem exists_normalizedOppositeToCoinduced :
    ∃ F : (I).V →ₗ[ℂ] (C).V, (I).Intertwines C F ∧ (ε).comp F = q :=
  (Q.normalizedCoinduction_lift Z I q (Q.comparisonCounit_intertwines.{u, u, u} L)).exists

/-- The parabolic comparison for the canonical normalized coinduced realization. -/
def normalizedOppositeToCoinduced : I ⟶ C :=
  let h := Q.exists_normalizedOppositeToCoinduced Z
  ofMap h.choose h.choose_spec.1

theorem normalizedOppositeToCoinduced_counit :
    (ε).comp (linearMap (Q.normalizedOppositeToCoinduced Z)) = q :=
  (Q.exists_normalizedOppositeToCoinduced Z).choose_spec.2

/-- The canonical normalized parabolic comparison is injective on an
irreducible weakly good inducing module. -/
theorem normalizedOppositeToCoinduced_injective (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Function.Injective (linearMap (Q.normalizedOppositeToCoinduced Z)) := by
  let : Nontrivial (L).V := hZ.1
  exact Q.rationalComparison_injective.{u, u, u} L C
    (Q.normalizedOppositeInduced_isIrreducible Z hZ lam hgood hχ) ε _
    (morphism_intertwines _) (Q.normalizedOppositeToCoinduced_counit Z)

set_option maxHeartbeats 650000 in
/-- For the canonical normalized realization the factorization is the
comparison into coinduction followed by the coinduced Levi form. -/
theorem exists_normalizedOppositeHermitianComparison (b : Z.InvariantHermitianForm γL) :
    ∃ (H : (I).InvariantHermitianForm γI) (G : C ⟶ Ih),
      (eH).comp (linearMap G) = (linearMap (Bmap(b))).comp ε ∧
      Q.normalizedOppositeToCoinduced Z ≫ G =
        formToRestrictedHermitianDual I γI hB Q.ambient_preservesBracket
          H.toForm H.lieInvariant H.compactInvariant := by
  obtain ⟨H, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  obtain ⟨G, hg, hf⟩ := Q.exists_normalizedOppositeHermitian_factorization hP hB Z b H hcoeff
    C ε (Q.normalizedCoinductionCounit_intertwines Z) (Q.normalizedOppositeToCoinduced Z)
    (Q.normalizedOppositeToCoinduced_counit Z)
  exact ⟨H, G, hg, hf⟩

end ClassicalFPP.ProperThetaStableParabolic
