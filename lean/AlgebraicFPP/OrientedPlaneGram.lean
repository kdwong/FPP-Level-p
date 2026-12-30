import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.SectionSixOriginalInvariantGram

/-! The invariant form on signed compact coordinate axes. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

private theorem signed_plane {H : Type} [AddCommGroup H] [Module ℂ H]
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (i : Fin a ⊕ Fin b) :
    s.basis e i = e i ∨ s.basis e i = -e i := by
  rw [PlaneSigns.basis,Basis.unitsSMul_apply]
  cases i with
  | inl i => cases h : s.top.flip i <;>
      simp [PlaneSigns.units,RowSigns.unit,h,Units.smul_def]
  | inr j => cases h : s.bottom.flip j <;>
      simp [PlaneSigns.units,RowSigns.unit,h,Units.smul_def]

private theorem signed_gram {V : Type} [AddCommGroup V] [Module ℝ V]
    (F : LinearMap.BilinForm ℝ V) {ι : Type} [Fintype ι] (b c : ι → V)
    (he : ∀ i, c i = b i ∨ c i = -b i)
    (hd : ∀ i j, F (b i) (b i) = F (b j) (b j))
    (ho : 3 ≤ Fintype.card ι → ∀ i j, i ≠ j → F (b i) (b j) = 0) :
    (∀ i j, F (c i) (c i) = F (c j) (c j)) ∧
    (3 ≤ Fintype.card ι → ∀ i j, i ≠ j → F (c i) (c j) = 0) := by
  constructor
  · intro i j
    rcases he i with hi|hi <;> rcases he j with hj|hj <;>
      simp only [hi,hj,map_neg,LinearMap.neg_apply,neg_neg,hd i j]
  intro h i j hij
  rcases he i with hi|hi <;> rcases he j with hj|hj <;>
    simp only [hi,hj,map_neg,LinearMap.neg_apply,ho h i j hij,neg_zero]

include C in
theorem oriented_plane_gram (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (∀ i j, D.weightForm ((e₀) i) ((e₀) i) = D.weightForm ((e₀) j) ((e₀) j)) ∧
    (3 ≤ Fintype.card (Fin a ⊕ Fin b) → ∀ i j, i ≠ j →
      D.weightForm ((e₀) i) ((e₀) j) = 0) := by
  refine signed_gram D.weightForm (basis₀) (e₀) (signed_plane s (basis₀))
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ) ?_
  intro h i j hij
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  exact signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ
    (Or.inr (h.trans (Nat.le_add_right _ _))) i j hij

end ClassicalFPP.SectionSix
