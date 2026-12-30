import AlgebraicFPP.RefinedBlockSupport
import AlgebraicFPP.GradedMatrixParabolic
import ClassicalFPP.UnitaryBlockInduction

/-! The parabolic, Levi and nilradical on an interval component
of a paired orthogonal grading. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open IsotropicRescaling
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [CommRing B] [HopfAlgebra ℂ B]
  {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P' p q} {C : UnitaryMatrixCoordinates F}
  {D L : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing L] [HopfAlgebra ℂ L]
  {d : UnitaryBlockDatum p q} {s : Set J} {j : Fin (p + q) → J}
  {c : J → ℂ} {a : ℂ}

theorem refined_block_parabolic (Q : ProperThetaStableParabolic P B)
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (H : ℂ ⊗[ℝ] g) (E : PairedLevel o s c a j) (hc : (φ H).val = diagonal c)
    (v : J → ℝ) (hv : ∀ i, v (o i) = -v i) (hfix : ∀ b k, b ∉ s → c b = c k → v b = v k)
    (he : (φ Q.grading.val).val = diagonal fun i ↦ (v i : ℂ))
    (ho : ∀ i k, v (j i) < v (j k) ↔ d.coordinateBlock i < d.coordinateBlock k)
    (R : C.BlockInductionCoordinates d D L)
    (w : J → ℂˣ) (x : block φ s H) (y : block φ sᶜ H)
    (X : g') (hX : ∀ i k, C.lie X i k = rescale w (φ x.val).val (j i) (j k)) :
    (x.val + y.val ∈ Q.q ↔ X ∈ R.parabolic) ∧
    (x.val + y.val ∈ Q.l ↔ X ∈ R.levi) ∧
    (x.val + y.val ∈ Q.u ↔ X ∈ R.radical ∧ y = 0) := by
  have heq (i k) : v (j i) = v (j k) ↔ d.coordinateBlock i = d.coordinateBlock k := by
    simp only [le_antisymm_iff,← not_lt,ho]
  have hh := E.rescaled_entries φ H hc v hv hfix w
  refine ⟨?_,?_,?_⟩
  · rw [Q.parabolic_matrix_iff (blockEntries φ) (blockEntries_injective φ) v he,R.parabolic_entries]
    simpa only [sub_neg,ho,hX,lt_self_iff_false,false_implies,and_true] using
      hh (fun t ↦ t < 0) x y
  · rw [Q.levi_matrix_iff (blockEntries φ) (blockEntries_injective φ) v he,R.levi_entries]
    simpa only [ne_eq,sub_eq_zero,heq,hX,not_true_eq_false,false_implies,and_true] using
      hh (fun t ↦ t ≠ 0) x y
  rw [Q.nilradical_matrix_iff (blockEntries φ) (blockEntries_injective φ) v he,R.radical_entries]
  simpa only [sub_pos,ho,hX,lt_self_iff_false,not_false_eq_true,true_implies] using
    hh (fun t ↦ ¬ 0 < t) x y

end ClassicalFPP.CompactFactor
