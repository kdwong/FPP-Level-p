import ClassicalFPP.SectionFiveQuaternionicCompactRho
import ClassicalFPP.SectionFiveQuaternionicCoordinateWeights
import ClassicalFPP.SectionFiveQuaternionicRowWeight
import ClassicalFPP.SectionFiveQuaternionicSiteRootOrder

/-! The original shifted compact weight has the prescribed site coordinates. -/

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFive

private theorem minusculeFullWeightBasis_repr_row {I : Type*}
    [Fintype I] [DecidableEq I] (a : I → ℂ) (i : I) :
    (minusculeFullWeightBasis (I := I)).repr (minusculeRowWeight a) i = a i := by
  have hb (j : I) : minusculeCartanCoordinate j = minusculeFullWeightBasis j :=
    LinearMap.ext (fun Z ↦ (minusculeFullWeightBasis_eval j Z).symm)
  simp [minusculeRowWeight, hb, Finsupp.single_apply]

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "W" => originalQuaternionicCompactWeightEquiv p q
local notation "D" => originalQuaternionicCompactWeightData p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

attribute [local irreducible] originalQuaternionicCompactWeightEquiv
  originalQuaternionicCoordinateWeight originalQuaternionicCompactCartanBasis

/-- A coordinate weight restricts to the prescribed row weight on each compact factor. -/
theorem originalQuaternionicCoordinateWeight_factors
    (a : Fin p → ℂ) (b : Fin q → ℂ) :
    originalQuaternionicCoordinateWeight p q (Sum.elim a b) =
      W (minusculeRowWeight a, minusculeRowWeight b) := by
  apply originalQuaternionicCompactWeightCoordinates_injective p q
  apply (originalQuaternionicCoordinateWeight_coordinates p q (Sum.elim a b)).trans
  funext i
  cases i with
  | inl i =>
    exact (originalQuaternionicCompactWeightCoordinates_inl p q _ _ i).trans
      (minusculeFullWeightBasis_repr_row a i) |>.symm
  | inr i =>
    exact (originalQuaternionicCompactWeightCoordinates_inr p q _ _ i).trans
      (minusculeFullWeightBasis_repr_row b i) |>.symm

private theorem minusculeRowWeight_shifted {r : ℕ} (α : Weight r) :
    minusculeRowWeight (fun i ↦ (α i : ℂ)) +
      2 • minusculeRowWeight (fun i : Fin r ↦ ((r - i.val : ℕ) : ℂ)) =
        minusculeRowWeight (fun i ↦ (site α i : ℂ)) := by
  simp only [minusculeRowWeight, site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    two_mul, add_smul, Finset.sum_add_distrib, two_smul]

/-- The weight mu plus twice compact rho is precisely the shifted-site weight. -/
theorem originalQuaternionicRowWeight_add_two_rho (α : Weight p) (β : Weight q) :
    originalQuaternionicRowWeight p q α β + 2 • (D).rho =
      originalQuaternionicCoordinateWeight p q
        (fun i ↦ (quaternionicSiteCoordinates α β i : ℂ)) := by
  let a := minusculeRowWeight (fun i : Fin p ↦ ((p - i.val : ℕ) : ℂ))
  let b := minusculeRowWeight (fun i : Fin q ↦ ((q - i.val : ℕ) : ℂ))
  have hrho : (D).rho = W (a, b) := originalQuaternionicCompactWeightData_rho p q
  calc
    _ = originalQuaternionicRowWeight p q α β + 2 • W (a, b) :=
      congrArg (fun ν ↦ originalQuaternionicRowWeight p q α β + 2 • ν) hrho
    _ = W (minusculeRowWeight (fun i ↦ (α i : ℂ)) + 2 • a,
        minusculeRowWeight (fun j ↦ (β j : ℂ)) + 2 • b) := by
      exact (congrArg (fun ν ↦ originalQuaternionicRowWeight p q α β + ν)
        (map_nsmul (W) 2 (a, b)).symm).trans
        (map_add (W)
          (minusculeRowWeight (fun i ↦ (α i : ℂ)),
            minusculeRowWeight (fun j ↦ (β j : ℂ))) (2 • (a, b))).symm
    _ = W (minusculeRowWeight (fun i ↦ (site α i : ℂ)),
        minusculeRowWeight (fun j ↦ (site β j : ℂ))) :=
      congrArg₂ (fun (x : Module.Dual ℂ (minusculeCartan (I := Fin p)))
        (y : Module.Dual ℂ (minusculeCartan (I := Fin q))) ↦ W (x, y))
        (minusculeRowWeight_shifted α) (minusculeRowWeight_shifted β)
    _ = _ := by
      have he := originalQuaternionicCoordinateWeight_factors p q
        (fun i ↦ (site α i : ℂ)) (fun j ↦ (site β j : ℂ))
      apply he.symm.trans
      apply congrArg (originalQuaternionicCoordinateWeight p q)
      funext i
      cases i <;> simp [quaternionicSiteCoordinates]

end ClassicalFPP.SectionFive
