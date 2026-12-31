import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixNorm
import ClassicalFPP.SectionSevenScalarLowest

/-! The named compact Cartan in mixed signature has the required
coordinate roots, shifts and form, including in the smallest ranks. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

private theorem chamber_roots {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Basis (Fin r ⊕ Fin b) ℂ V) (f : Fin r ⊕ Fin b → Dual ℂ V)
    (H T : V) (roots : Set (Dual ℂ V))
    (he : ⇑E.dualBasis = f) (ht : H = T)
    (hl : ∀ i, 0 < (f (.inl i) T).re) (hr : ∀ i, 0 < (f (.inr i) T).re)
    (hls : StrictAnti fun i ↦ (f (.inl i) T).re)
    (hrs : StrictAnti fun i ↦ (f (.inr i) T).re)
    (h : roots = compactRowCoordinateRoots (Fin 0) (fun i ↦ f (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun i ↦ f (.inr i))) :
    PlaneChamber E H ∧ roots =
      compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun i ↦ E.dualBasis (.inr i)) := by
  subst f T
  refine ⟨⟨?_,hls,hrs⟩,h⟩
  rintro (i|i)
  · exact hl i
  exact hr i

variable {r b : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
    [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
    (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
    (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
    (D : CompactWeightData P) {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
    (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
local notation "E₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0) (Fin r)
  (Fin 1) (Fin b) P D hθ hD)
local notation "e₀" => signatureChosenCompactDualBasis (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD

include C hpos in
theorem mixed_compact_coordinates : PlaneCoordinates D (E₀) := by
  have a := chamber_roots (E₀) _ _ _ _ (chosen_basis_eq P hθ D hD) hpos
    (signatureChosenPositiveElement_first_pos (Fin 0) (Fin 1) P D hθ hD)
    (signatureChosenPositiveElement_second_pos (Fin 0) (Fin 1) P D hθ hD)
    (signatureChosenPositiveElement_first_strictAnti (Fin 0) (Fin 1) P D hθ hD)
    (signatureChosenPositiveElement_second_strictAnti (Fin 0) (Fin 1) P D hθ hD)
    (signature_chosen_compact_roots (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD)
  exact ⟨a.1,a.2,compact_coroot_proportional (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD,
    signature_original_shifted_weight_coordinates P D hθ hD hpos (by decide) (by decide),
    signature_compact_weightForm_scalar_gram P hθ D Q C hD (by decide) (by decide) (Or.inl rfl)⟩

#print axioms mixed_compact_coordinates
end ClassicalFPP.SectionSeven
