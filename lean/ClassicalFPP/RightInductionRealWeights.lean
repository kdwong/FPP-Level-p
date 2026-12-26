import ClassicalFPP.RightInductionLeviTypeDisplacement
import ClassicalFPP.LowestTypeShiftedNorm
import ClassicalFPP.ChamberProjectionSupport

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- The root displacement changes a compact weight by a real weight. -/
theorem RightInductionRootDisplacement.isRealWeight (b : C.RightInductionRootDisplacement) :
    C.IsRealWeight (RightInductionRootDisplacement.weight C b) := by
  let E := C.realWeightSpace
  change (RightInductionRootDisplacement.weight C b) ∈ E
  unfold RightInductionRootDisplacement.weight
  refine E.add_mem (E.add_mem (E.add_mem (E.neg_mem ?_) ?_) ?_) ?_
  · apply list_sum_mem
    intro β hβ
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hβ
    exact C.compactRoot_real_on_imaginary α.val
  · apply list_sum_mem
    intro β hβ
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hβ
    exact C.isRealWeight_root α.val
  · exact E.sum_mem (fun α _ ↦ C.compactRoot_real_on_imaginary α.val)
  · exact E.sum_mem (fun α _ ↦ C.compactRoot_real_on_imaginary α.val)

/-- The shifted highest weight of any occurring compact type of right
induction is real when the prescribed shifted parameter is real. -/
theorem rightInduction_shiftedHighestWeight_isReal
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (n : ℕ) (T : GKModule.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : P.k) v = η x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    C.IsRealWeight (η + 2 • D.rho) := by
  obtain ⟨σ, ζ, a, hσocc, hσ, he⟩ :=
    C.exists_rightInduction_leviType_displacement Z n T hT η v hv hcart hpos f hf
  let E := C.realWeightSpace
  have hΔ : ζ - ξ ∈ E :=
    C.isRealWeight_sub_of_occurring_leviHighestWeights Z hZ τ σ ξ ζ hτ hσ hτocc hσocc
  have hr : η + 2 • D.rho ∈ E := by
    have h : η + (2 : ℕ) • D.rho = (μ + (2 : ℕ) • D.rho) + ((ζ - ξ) + (RightInductionRootDisplacement.weight C a)) := by
      rw [he, hμ]
      abel
    rw [h]
    exact E.add_mem «hλ».1.1 (E.add_mem hΔ (RightInductionRootDisplacement.isRealWeight C a))
  exact hr

/-- Every occurring compact highest weight of right induction from
irreducible data admits a projected parameter in a stable chamber. -/
theorem exists_rightInduction_projectedParameter
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (n : ℕ) (T : GKModule.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : P.k) v = η x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ∃ (b : (R).Base) («λ'» : C.Weight),
      (∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α) ∧
      C.IsDominantFor b (η + 2 • D.rho) ∧
      C.IsProjectionFor b
        (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'» := by
  have hr := C.rightInduction_shiftedHighestWeight_isReal
    Z hZ τ ξ μ «λ» hτ hτocc hμ «hλ» n T hT η v hv hcart hpos f hf
  let E := C.realWeightSpace
  obtain ⟨b, hb, hx⟩ := C.exists_isDominantFor_thetaStable_base _ hr
  have hρ : (fullHalfSumFor (Q := Q) b).comp C.includeCompact ∈ E :=
    C.rootSpan_restrict_real (signedFullRootWeight_mem_rootSpan (Q := Q) _)
  obtain ⟨«λ'», «hλ'»⟩ := C.exists_isProjectionFor b _ (E.sub_mem hr hρ)
  exact ⟨b, «λ'», hb, hx, «hλ'»⟩


/-- Real shifted highest weights in the selected constituent follow
from their occurrences in the actual middle-degree induction. -/
theorem selected_shiftedHighestWeight_isReal
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    {X : HarishChandraAction P V} (S : BottomLayerSubquotient Q Z X)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs X.compactAction) :
    C.IsRealWeight (η + 2 • D.rho) := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ η hδ
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom Z S δ hocc
  exact C.rightInduction_shiftedHighestWeight_isReal Z hZ τ ξ μ «λ» hτ hτocc hμ «hλ»
    Q.degree T (P.compactTypePairLift_irreducible C.ambientPoints δ) η v hv hcart hpos f hf

end ClassicalFPP.BottomLayerCartan
