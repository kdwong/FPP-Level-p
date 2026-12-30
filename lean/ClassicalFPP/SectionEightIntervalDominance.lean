import ClassicalFPP.SectionEightIntervalCartan
import ClassicalFPP.SectionEightPairing

/-! Dominance of the compactly shifted lowest weight in the chosen full
chamber. The scale of the root pairing may depend on the root. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)]

namespace StarCoordinates
variable (C : StarCoordinates D n) {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)

/-- On each restricted root the sign of the weight pairing is the sign
of the evaluation on the corresponding diagonal. -/
theorem pairing_nonneg_iff (x : Fin n → ℝ) (α : Q.C.h.root) :
    0 ≤ D.weightForm (realCoordinateWeightMap C.basis x) (T.root α) ↔
      0 ≤ (T.root α (C.diagonalElement x)).re := by
  have hr : T.root α ∈ Set.range T.root := ⟨α,rfl⟩
  rw [C.restricted_range T] at hr
  rcases hr.2 with ⟨⟨i⟩,_⟩ | ⟨i,j,hij,he|he|he⟩
  · exact Fin.elim0 i
  · obtain ⟨a,ha,he'⟩ := C.difference_formula T hij
    rw [he,he',LinearMap.sub_apply,C.diagonalElement_apply,C.diagonalElement_apply,
      Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h ha,fun h ↦ mul_nonneg ha.le h⟩
  · obtain ⟨a,ha,he'⟩ := C.sum_formula T hij
    rw [he,he',LinearMap.add_apply,C.diagonalElement_apply,C.diagonalElement_apply,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h ha,fun h ↦ mul_nonneg ha.le h⟩
  obtain ⟨a,ha,he'⟩ := C.sum_formula T hij
  rw [he,map_neg,he',LinearMap.neg_apply,LinearMap.add_apply,C.diagonalElement_apply,
    C.diagonalElement_apply,Complex.neg_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_re,neg_nonneg,neg_nonneg]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h ha,fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

theorem dominant_diagonal_iff (x : Fin n → ℝ) :
    T.Dominant (fun _ ↦ True) (realCoordinateWeightMap C.basis x) ↔
      ∀ α, Q.C.rootBase.IsPos α → 0 ≤ (T.root α (C.diagonalElement x)).re := by
  constructor
  · exact fun h α ha ↦ (C.pairing_nonneg_iff T x α).mp (h.2 α trivial ha)
  intro h
  exact ⟨C.real_weight T x,fun α _ ha ↦ (C.pairing_nonneg_iff T x α).mpr (h α ha)⟩

end StarCoordinates

namespace DiagonalChamber
variable {C : StarCoordinates D n} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)

include hm hp in
theorem dominant :
    (T.bottom hD L hd hK hP).Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho) := by
  rw [C.shifted_weight hm hp]
  exact (C.dominant_diagonal_iff _ (S).shifted).mpr (T.positive_on_shifted hD L hd hK hP)

end DiagonalChamber
end ClassicalFPP.SectionEight
