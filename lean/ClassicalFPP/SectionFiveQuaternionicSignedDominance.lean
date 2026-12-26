import ClassicalFPP.SectionFiveQuaternionicCompactDominance
import ClassicalFPP.SectionFiveQuaternionicUnitaryWeightComparison

/-! Compact dominance of the admissible signed quaternionic rows. -/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "W" => originalQuaternionicCoordinateWeight p q
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}

/-- Nonnegative decreasing integral rows give dominant actual compact weights. -/
theorem originalQuaternionicIntegerWeight_compactDominant
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
    (a : Fin p → ℤ) (b : Fin q → ℤ)
    (ha : Antitone a) (hb : Antitone b) (hap : ∀ i, 0 ≤ a i) (hbp : ∀ j, 0 ≤ b j) :
    C.compactDominant (W (Sum.elim (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)))) := by
  let a₀ : Weight p := fun i ↦ (a i).toNat
  let b₀ : Weight q := fun j ↦ (b j).toNat
  have hca (i : Fin p) : (a₀ i : ℤ) = a i := by
    have hi := hap i
    dsimp [a₀]
    omega
  have hcb (j : Fin q) : (b₀ j : ℤ) = b j := by
    have hj := hbp j
    dsimp [b₀]
    omega
  have ha₀ : Antitone a₀ := by
    intro i j hij
    have hi := hca i
    have hj := hca j
    have hh := ha hij
    omega
  have hb₀ : Antitone b₀ := by
    intro i j hij
    have hi := hcb i
    have hj := hcb j
    have hh := hb hij
    omega
  have he : originalQuaternionicRowWeight p q a₀ b₀ =
      W (Sum.elim (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))) := by
    apply (originalQuaternionicCoordinateWeight_factors p q
      (fun i ↦ (a₀ i : ℂ)) (fun j ↦ (b₀ j : ℂ))).symm.trans
    apply congrArg W
    funext i
    cases i with
    | inl i =>
      change (a₀ i : ℂ) = (a i : ℂ)
      exact_mod_cast hca i
    | inr j =>
      change (b₀ j : ℂ) = (b j : ℂ)
      exact_mod_cast hcb j
  exact (congrArg C.compactDominant he).mp
    (originalQuaternionicRowWeight_compactDominant p q C a₀ b₀ ha₀ hb₀)

/-- The two admissible signed rows satisfy the compact-dominance hypotheses of the bottom-layer theorem. -/
theorem originalQuaternionicSignedWeight_compactDominant
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
    (a : Weight p) (b : Weight q)
    (s : Fin p ⊕ Fin p) (t : Fin q ⊕ Fin q)
    (hs : Antitone (minusculeShift a s) ∧ ∀ i, 0 ≤ minusculeShift a s i)
    (ht : Antitone (minusculeShift b t) ∧ ∀ j, 0 ≤ minusculeShift b t j) :
    C.compactDominant ((show C.Weight from originalQuaternionicRowWeight p q a b) +
      (show C.Weight from originalQuaternionicSignedShift p q s t)) :=
  (congrArg C.compactDominant (originalQuaternionicSignedWeight_coordinates p q a b s t)).mpr
    (originalQuaternionicIntegerWeight_compactDominant p q C _ _ hs.1 ht.1 hs.2 ht.2)

end ClassicalFPP.SectionFive
