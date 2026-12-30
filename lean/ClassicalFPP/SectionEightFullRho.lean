import ClassicalFPP.SectionEightChambers
import ClassicalFPP.SectionEightRestriction

/-! The full half-sum and its expansion in a compatible chamber. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

def sign (i j : Fin n) : ℝ := chamberSign C.basis T.positiveElement i j

theorem sign_ne (i j : Fin n) (h : i < j) : C.sign T i j ≠ 0 :=
  chamberSign_ne _ _ i j h

theorem sign_symm (i j : Fin n) : C.sign T i j = C.sign T j i :=
  chamberSign_symm _ _ i j

theorem full_positive_image :
    (Finset.univ.filter (fun α ↦ True ∧ Q.C.rootBase.IsPos α)).image T.root =
      ((pairs n).image (difference C.basis)) ∪ ((pairs n).image (sumRoot C.basis (C.sign T))) := by
  simp only [true_and,C.positive T]
  exact positive_image C.basis T.positiveElement T.root (C.restricted_range T)
    (C.regular T) (C.compact_order T)

theorem full_rho : T.rho (fun _ ↦ True) =
    (1/2 : ℂ) • ((∑ p ∈ pairs n, difference C.basis p) +
      (∑ p ∈ pairs n, sumRoot C.basis (C.sign T) p)) := by
  have he := congrArg (fun s ↦ ∑ v ∈ s, v) (C.full_positive_image T)
  rw [Finset.sum_image (C.root_injective T).injOn,
    Finset.sum_union (difference_disjoint_sumRoot C.basis (C.sign_ne T)),
    Finset.sum_image (difference_inj C.basis),
    Finset.sum_image (sumRoot_inj C.basis (C.sign_ne T))] at he
  rw [BottomLayerCartan.rho,← he]
  congr 2
  ext α
  simp

theorem dominant_iff (v : Module.Dual ℂ D.h) :
    T.Dominant (fun _ ↦ True) v ↔ T.IsRealWeight v ∧
      (∀ p ∈ pairs n, 0 ≤ D.weightForm v (difference C.basis p)) ∧
      (∀ p ∈ pairs n, 0 ≤ D.weightForm v (sumRoot C.basis (C.sign T) p)) := by
  have he : T.Dominant (fun _ ↦ True) v ↔ T.IsRealWeight v ∧
      ∀ α ∈ (Finset.univ.filter (fun α ↦ True ∧ Q.C.rootBase.IsPos α)).image T.root,
        0 ≤ D.weightForm v α := by
    simp only [BottomLayerCartan.Dominant,Finset.forall_mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and,true_implies]
  rw [he,C.full_positive_image T]
  simp only [Finset.forall_mem_union,Finset.forall_mem_image]

end StarCoordinates
end ClassicalFPP.SectionEight
