import ClassicalFPP.SectionNineBalanced
import ClassicalFPP.SectionNineRealWeights
import ClassicalFPP.SectionNineOrientation
import ClassicalFPP.SectionSevenHighestComparison

/-! The sign of the last coordinate for the even principal series. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {m N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {μ τ : Fin N → ℕ}

namespace TypeBD.Matrices
variable (M : Matrices D (m+1) false)
open Rows TypeC


def e (i : Fin (m+1)) : Module.Dual ℂ D.h :=
  (LinearMap.proj i).comp M.q.toLinearMap

def ones : D.h := M.q.symm (fun _ ↦ 1)

theorem eval_ones (i : Fin (m+1)) : M.e i M.ones = 1 := by
  simp [e,ones]

open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
theorem negative_ones (α : D.h.root) (ha : (α.1 D.positiveElement).re < 0) :
    (α.1 M.ones).re ≤ 0 := by
  obtain ⟨x,_,i,j,_,he⟩ := exists_matrix_weight_entry M.compact.toLinearMap
    M.compact_injective M.coord M.entry α.1
  rw [he,M.coord_eval,M.coord_eval] at ha ⊢
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | simp [ones,entries]
  all_goals simp [entries] at ha
  all_goals linarith [M.nonneg i,M.nonneg j]

/-- On restriction of a compact type to the rotations in the m+1
planes, the permitted weights on the diagonal circle are sums of the
plane degrees with nonnegative even increments. -/
def SeriesSupport (ℓ : Fin (m+1) → ℕ) (c : RationalRepresentation A₀ V) : Prop :=
  ∀ δ : CompactType A₀, δ.Occurs c →
    ∃ b : Fin (m+1) → ℕ,
      let T := P.compactTypePairLift C.ambientPoints δ
      (T.action (M.ones : P.k)).eigenspace (∑ a, ((ℓ a : ℂ) + 2 * b a)) ≠ ⊥

def Constituent (κ : Fin (m+1) → ℕ) (δ : CompactType A₀) : Prop :=
  D.IsHighestWeight δ (weight M.q (row κ)) ∨
    0 < κ (Fin.last m) ∧ D.IsHighestWeight δ (rowWeight (D := D) M.e (negative κ))

theorem positive_of_occurs {κ ℓ : Fin (m+1) → ℕ} {c : RationalRepresentation A₀ V}
    (hp : M.SeriesSupport C ℓ c) (δ : CompactType A₀) (ho : δ.Occurs c)
    (hs : 0 < κ (Fin.last m) → ∑ a, κ a = ∑ a, ℓ a)
    (h : M.Constituent κ δ) :
    D.IsHighestWeight δ (weight M.q (row κ)) := by
  rcases h with h|⟨hκ,hδ⟩
  · exact h
  obtain ⟨b,hb⟩ := hp δ ho
  exact (hb (excludes_negative C M.e M.ones M.eval_ones M.negative_ones
    (hs hκ) hκ δ hδ b)).elim

theorem isotypic_le {c : RationalRepresentation A₀ V}
    {b : Bool} {F : Factor} (hN : N = (m+1)+(m+1)) (hn : m+1 ≤ N)
    (hm : Admissible N μ) (hp : evenCount μ = oddCount μ)
    (hs : M.SeriesSupport C (restrictRow hn μ) c) (ht : RealChange μ F b τ)
    {δ θ : CompactType A₀} (hδ : M.Constituent (restrictRow hn τ) δ)
    (hθ : D.IsHighestWeight θ (weight M.q (row (restrictRow hn τ)))) :
    δ.isotypic c ≤ θ.isotypic c := by
  by_cases ho : δ.Occurs c
  · exact SectionSeven.same_highest_isotypic C
      (M.positive_of_occurs C hs δ ho (ht.split_size hN hn hm hp) hδ) hθ c
  rw [δ.isotypic_eq_bot_of_absent c ho]
  exact bot_le

end TypeBD.Matrices
end ClassicalFPP.SectionNine
