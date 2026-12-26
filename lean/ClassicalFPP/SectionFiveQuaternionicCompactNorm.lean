import ClassicalFPP.SectionFiveQuaternionicUnitaryWeightComparison
import ClassicalFPP.SectionFourUnitaryReversalSites

/-! Original compact norms and the shifted sites preserved by unitary reorientation. -/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- The two descriptions retain exactly the same shifted sites, with multiplicities. -/
theorem quaternionicUnitaryWeight_shiftedSites {p q : ℕ} (a : Weight p) (b : Weight q) :
    unitaryShiftedSites (quaternionicUnitaryWeight a b) = (sites a b).map (fun n : ℕ ↦ (n : ℝ)) := by
  have ht (i : Fin p) : unitaryTopSite (quaternionicUnitaryWeight a b) i = (site a i : ℝ) := by
    dsimp [unitaryTopSite, quaternionicUnitaryWeight]
    linear_combination folded_sites a i
  have hb (j : Fin q) : unitaryBottomSite (quaternionicUnitaryWeight a b) j = (site b j : ℝ) := by
    dsimp [unitaryBottomSite, quaternionicUnitaryWeight]
    linear_combination folded_sites b j
  simp only [unitaryShiftedSites, sites, rowSites, Multiset.map_add, Multiset.map_map]
  exact congrArg₂ (· + ·)
    (Multiset.map_congr rfl (fun i _ ↦ ht i)) (Multiset.map_congr rfl (fun j _ ↦ hb j))

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The squared original compact norm is the sum of the squared shifted sites. -/
theorem originalQuaternionicRowWeight_cost_sites (a : Weight p) (b : Weight q) :
    (D).cost (originalQuaternionicRowWeight p q a b) =
      ((sites a b).map (fun n : ℕ ↦ (n : ℝ) ^ 2)).sum := by
  let shifted := originalQuaternionicRowWeight p q a b + 2 • (D).rho
  have hcoords : originalQuaternionicCompactWeightCoordinates p q shifted =
      fun i ↦ (quaternionicSiteCoordinates a b i : ℂ) :=
    (congrArg (originalQuaternionicCompactWeightCoordinates p q)
      (originalQuaternionicRowWeight_add_two_rho p q a b)).trans
        (originalQuaternionicCoordinateWeight_coordinates p q _)
  have hform : (D).cost (originalQuaternionicRowWeight p q a b) =
      (star (originalQuaternionicCompactWeightCoordinates p q shifted) ⬝ᵥ
        originalQuaternionicCompactWeightCoordinates p q shifted).re :=
    originalQuaternionicCompactCoordinateForm_apply p q shifted shifted
  apply hform.trans
  rw [hcoords]
  simp only [dotProduct, Complex.re_sum, Fintype.sum_sum_type, Pi.star_apply,
    Complex.star_def, sites, rowSites, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  simp [quaternionicSiteCoordinates, Complex.mul_re, pow_two, List.sum_ofFn]

/-- The common shifted-site description identifies the original and unitary compact norms. -/
theorem originalQuaternionicRowWeight_cost_unitary (a : Weight p) (b : Weight q) :
    (D).cost (originalQuaternionicRowWeight p q a b) = (quaternionicUnitaryWeight a b).cost := by
  rw [← unitaryShiftedSites_square_sum, quaternionicUnitaryWeight_shiftedSites, Multiset.map_map]
  exact originalQuaternionicRowWeight_cost_sites p q a b

/-- Preservation of the shifted-site multiset preserves the full original compact norm. -/
theorem originalQuaternionicRowWeight_cost_eq_of_sites
    (a a' : Weight p) (b b' : Weight q) (h : sites a b = sites a' b') :
    (D).cost (originalQuaternionicRowWeight p q a b) =
      (D).cost (originalQuaternionicRowWeight p q a' b') :=
  (originalQuaternionicRowWeight_cost_sites p q a b).trans
    ((congrArg (fun S : Multiset ℕ ↦ (S.map (fun n : ℕ ↦ (n : ℝ) ^ 2)).sum) h).trans
      (originalQuaternionicRowWeight_cost_sites p q a' b').symm)

end ClassicalFPP.SectionFive
