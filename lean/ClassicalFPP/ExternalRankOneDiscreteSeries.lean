import ClassicalFPP.CartanInducedRankOne

/-! The rank-one specialization of the supplied SR--V Proposition 4.2.

The representations in this assertion are the actual normalized
compact-Cartan cohomological inductions. The assertion is an explicit
external hypothesis, separate from every application to Lemma 4.4.
It does not assert the ordinary-induction comparison of SR--V Theorem 4.3.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour RankOneCartan
attribute [local instance] LieRing.ofAssociativeRing
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 1) ℝ) :=
  isKilling_complexification

local notation "P" => originalSymplecticCartanPair 1
local notation "D" => originalNativeCompactWeightData 1

/-- The actual algebraic conclusions of the compact-Cartan discrete-series
correspondence in rank one: irreducibility, the Harish--Chandra condition,
the prescribed lowest circle weight, and the specified infinitesimal character. -/
def RankOneDiscreteSeriesConclusion (Z : Representations.{0} (P).pairCoordinates)
    (k : ℤ) (lambda : ℂ) : Prop :=
  Z.IsHarishChandra ∧ Z.IsIrreducible ∧
    (∃ δ : CompactType (compactSymplecticCoordinateAlgebra 1),
      (D).IsLowest Z.coaction δ ∧
        (D).IsHighestWeight δ (originalNativeCompactWeight 1 (fun _ ↦ (k : ℂ)))) ∧
    HasInfinitesimalCharacter Z.action
      ((originalLowestPositiveCartan 1 (fun _ ↦ k) (fun _ _ _ ↦ le_refl k)).centralCharacter
        (lambda • originalNativeFullWeightBasis 1 (0 : Fin 1)))

/-- The supplied rank-one specialization of SR--V Proposition 4.2.
The fine circle character is trivial, the Harish--Chandra parameters are
1 and -1, and the lowest circle weights are 2 and -2. These are properties
of the actual Cartan-induced representations, not of replacement modules
having the same infinitesimal character. No axiom asserting this proposition
is introduced. The full disconnected GL(2,R) representation is not asserted here. -/
def Proposition42RankOneStatement : Prop :=
  RankOneDiscreteSeriesConclusion positiveInduced 2 1 ∧
    RankOneDiscreteSeriesConclusion negativeInduced (-2) (-1)

theorem positiveWeight_signedContent : signedContent positiveWeight = fun _ ↦ 1 := by
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  norm_num [positiveWeight, signedContent, absoluteSites, site, splitSymplecticContent,
    Multiset.filter_singleton]

theorem negativeWeight_signedContent : signedContent negativeWeight = fun _ ↦ -1 := by
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  norm_num [negativeWeight, signedContent, absoluteSites, site, splitSymplecticContent,
    Multiset.filter_singleton]

/-- The supplied correspondence fixes the two lowest circle weights of
the actual normalized Cartan inductions. -/
theorem rank_one_Cartan_induced_lowest_weights (h42 : Proposition42RankOneStatement) :
    (∃ δ : CompactType (compactSymplecticCoordinateAlgebra 1),
      (D).IsLowest positiveInduced.coaction δ ∧
        (D).IsHighestWeight δ (originalNativeCompactWeight 1 (fun _ ↦ 2))) ∧
    (∃ δ : CompactType (compactSymplecticCoordinateAlgebra 1),
      (D).IsLowest negativeInduced.coaction δ ∧
        (D).IsHighestWeight δ (originalNativeCompactWeight 1 (fun _ ↦ -2))) := by
  constructor
  · simpa using h42.1.2.2.1
  · simpa using h42.2.2.2.1

end ClassicalFPP.OrdinaryInduction
