import ClassicalFPP.SectionFiveQuaternionicUnitaryWeight
import ClassicalFPP.SectionFiveQuaternionicSignedSignatureTransfer
import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput

/-! The exact compact-weight identities for a unitary directional shift. -/

noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem minusculeRowWeight_add_signed {r : ℕ}
    (a : Fin r → ℂ) (s : Fin r ⊕ Fin r) :
    minusculeRowWeight (fun k ↦ a k + Sum.elim
      (fun i ↦ if k = i then 1 else 0) (fun i ↦ if k = i then -1 else 0) s) =
        minusculeRowWeight a + minusculeSignedWeight s := by
  classical
  cases s <;> simp [minusculeRowWeight, minusculeSignedWeight, add_smul,
    Finset.sum_add_distrib, ite_smul]

private theorem minusculeRowWeight_nat_signed {r : ℕ} (α : Weight r) (s : Fin r ⊕ Fin r) :
    minusculeRowWeight (fun k ↦ (minusculeShift α s k : ℂ)) =
      minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight s := by
  have he : (fun k ↦ (minusculeShift α s k : ℂ)) = fun k ↦ (α k : ℂ) + Sum.elim
      (fun i ↦ if k = i then 1 else 0) (fun i ↦ if k = i then -1 else 0) s := by
    funext k
    cases s <;> rename_i i <;> by_cases hk : k = i <;> simp [minusculeShift, hk]
  exact (congrArg minusculeRowWeight he).trans (minusculeRowWeight_add_signed _ s)

variable (p q : ℕ)
local notation "W" => originalQuaternionicCoordinateWeight p q
local notation "E" => originalQuaternionicCompactWeightEquiv p q
attribute [local irreducible] originalQuaternionicCompactWeightEquiv originalQuaternionicCoordinateWeight

/-- A unitary compact weight expressed on the original quaternionic compact Cartan. -/
def quaternionicUnitaryCoordinateWeight (μ : UnitaryWeight p q) :=
  W (Sum.elim (fun i ↦ (μ.top i : ℂ)) (fun j ↦ (μ.bottom j : ℂ)))

/-- The signed tensor weight is the coordinate weight of the two signed rows. -/
theorem originalQuaternionicSignedWeight_coordinates (α : Weight p) (β : Weight q)
    (s : Fin p ⊕ Fin p) (t : Fin q ⊕ Fin q) :
    originalQuaternionicRowWeight p q α β + originalQuaternionicSignedShift p q s t =
      W (Sum.elim (fun i ↦ (minusculeShift α s i : ℂ))
        (fun j ↦ (minusculeShift β t j : ℂ))) := by
  have ha := minusculeRowWeight_nat_signed α s
  have hb := minusculeRowWeight_nat_signed β t
  exact (originalQuaternionicRowWeight_add_signedShift p q α β s t).trans
    ((congrArg E (Prod.ext ha.symm hb.symm)).trans
      (originalQuaternionicCoordinateWeight_factors p q _ _).symm)

/-- The unitary directional change is exactly the signed quaternionic tensor weight. -/
theorem quaternionicUnitaryCoordinateWeight_shift (μ : UnitaryWeight p q)
    (direction : UnitaryDirection) (i : Fin p) (j : Fin q) :
    quaternionicUnitaryCoordinateWeight p q (μ.shift direction i j) =
      quaternionicUnitaryCoordinateWeight p q μ + originalQuaternionicSignedShift p q
        (if direction = .plus then .inl i else .inr i)
        (if direction = .plus then .inr j else .inl j) := by
  let s := if direction = .plus then Sum.inl i else Sum.inr i
  let t := if direction = .plus then Sum.inr j else Sum.inl j
  have ha : minusculeRowWeight (fun k ↦ ((μ.shift direction i j).top k : ℂ)) =
      minusculeRowWeight (fun k ↦ (μ.top k : ℂ)) + minusculeSignedWeight s := by
    have he : (fun k ↦ ((μ.shift direction i j).top k : ℂ)) = fun k ↦ (μ.top k : ℂ) + Sum.elim
        (fun i ↦ if k = i then 1 else 0) (fun i ↦ if k = i then -1 else 0) s := by
      funext k
      cases direction <;> by_cases hk : k = i <;> simp [UnitaryWeight.shift, s, hk]
    exact (congrArg minusculeRowWeight he).trans (minusculeRowWeight_add_signed _ s)
  have hb : minusculeRowWeight (fun k ↦ ((μ.shift direction i j).bottom k : ℂ)) =
      minusculeRowWeight (fun k ↦ (μ.bottom k : ℂ)) + minusculeSignedWeight t := by
    have he : (fun k ↦ ((μ.shift direction i j).bottom k : ℂ)) = fun k ↦ (μ.bottom k : ℂ) + Sum.elim
        (fun i ↦ if k = i then 1 else 0) (fun i ↦ if k = i then -1 else 0) t := by
      funext k
      cases direction <;> by_cases hk : k = j <;> simp [UnitaryWeight.shift, t, hk, sub_eq_add_neg]
    exact (congrArg minusculeRowWeight he).trans (minusculeRowWeight_add_signed _ t)
  calc
    _ = E (minusculeRowWeight (fun k ↦ ((μ.shift direction i j).top k : ℂ)),
        minusculeRowWeight (fun k ↦ ((μ.shift direction i j).bottom k : ℂ))) :=
      originalQuaternionicCoordinateWeight_factors p q _ _
    _ = E (minusculeRowWeight (fun k ↦ (μ.top k : ℂ)) + minusculeSignedWeight s,
        minusculeRowWeight (fun k ↦ (μ.bottom k : ℂ)) + minusculeSignedWeight t) :=
      congrArg E (Prod.ext ha hb)
    _ = E (minusculeRowWeight (fun k ↦ (μ.top k : ℂ)),
        minusculeRowWeight (fun k ↦ (μ.bottom k : ℂ))) +
          E (minusculeSignedWeight s, minusculeSignedWeight t) :=
      map_add E (minusculeRowWeight (fun k ↦ (μ.top k : ℂ)),
        minusculeRowWeight (fun k ↦ (μ.bottom k : ℂ)))
        (minusculeSignedWeight s, minusculeSignedWeight t)
    _ = _ := congrArg (fun w ↦ w + E (minusculeSignedWeight s, minusculeSignedWeight t))
      (originalQuaternionicCoordinateWeight_factors p q _ _).symm

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Every signed row weight is real on the imaginary compact-real Cartan. -/
theorem originalQuaternionicSignedWeight_real (α : Weight p) (β : Weight q)
    (s : Fin p ⊕ Fin p) (t : Fin q ⊕ Fin q)
    (T : originalQuaternionicCompactCartan p q) (Y : (P).kReal)
    (hT : ((T : (P).k) : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) =
      Complex.I ⊗ₜ[ℝ] (Y : quaternionicSymplecticRealLie ε)) :
    ((originalQuaternionicRowWeight p q α β + originalQuaternionicSignedShift p q s t) T).im = 0 := by
  let a : Fin p ⊕ Fin q → ℝ := Sum.elim
    (fun i ↦ (minusculeShift α s i : ℝ)) (fun j ↦ (minusculeShift β t j : ℝ))
  have he : originalQuaternionicRowWeight p q α β + originalQuaternionicSignedShift p q s t =
      W (fun i ↦ (a i : ℂ)) := by
    apply (originalQuaternionicSignedWeight_coordinates p q α β s t).trans
    apply congrArg W
    funext i
    cases i <;> simp [a]
  exact (congrArg (fun w : Module.Dual ℂ (originalQuaternionicCompactCartan p q) ↦
    (w T).im) he).trans (originalQuaternionicCoordinateWeight_real p q a T Y hT)

end ClassicalFPP.SectionFive
