import ClassicalFPP.SectionSixPolarRotation
import ClassicalFPP.SectionSixLeadingAxes

/-! The final real axes of a diagonal compact basis. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V K : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  {s r l δ : ℕ} {ρ : Representation ℂ K V}

open VectorIndex
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {e : Fin s → Dual ℂ D.h}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)} {X : RationalAction κ ρ}

/-- The final $2l+δ$ axes, after the first r isotropic planes. -/
structure RealAxes (B : RowBasis P e δ X) (r : ℕ) (b : VectorIndex l δ → V) : Prop where
  size : r + l = s
  plus : ∀ (i : Fin l) (j : Fin s), j.val = r + i.val → B.b (.inl j) = polar b i false
  minus : ∀ (i : Fin l) (j : Fin s), j.val = r + i.val → B.b (.inr (.inl j)) = polar b i true
  axis : ∀ z, B.b (.inr (.inr z)) = b (.inr (.inr z))

variable {B : RowBasis P e δ X} {b : VectorIndex l δ → V}
  (L : RealAxes B r b) (Q : OrthogonalForm ρ) (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (ord : RowOrder D.positiveElement e) (k : K) (neg : Bool)

local notation "O" => B.oriented Q hs ord k neg (orientUnit neg)

include L in
theorem RealAxes.initial (i : Fin s) (hi : i.val < r) (he : δ = 0 → 0 < l) :
    ρ k ((O).leading i.val) = B.b (.inl i) := by
  rw [OrthogonalWeightBasis.leading_at]
  change ρ k (B.rotateBasis _ _ _ _) = _
  rw [B.rotateBasis_apply]
  have ht : ¬(δ = 0 ∧ i.val + 1 = s ∧ neg) := by
    have := L.size
    omega
  simp [scale, turn, ht]

include L in
theorem RealAxes.pair (i : Fin l) :
    ρ k ((O).leading (r + i.val)) = polar b i (endpoint δ i neg) := by
  have hn := L.size
  let j : Fin s := ⟨r + i.val, by omega⟩
  rw [show r + i.val = j.val from rfl, OrthogonalWeightBasis.leading_at]
  change ρ k (B.rotateBasis _ _ _ _) = _
  rw [B.rotateBasis_apply]
  have he : j.val + 1 = s ↔ i.val + 1 = l := by dsimp [j]; omega
  simp only [turn, scale, he, Units.val_one, one_smul, endpoint]
  cases neg <;> by_cases h : δ = 0 ∧ i.val + 1 = l <;>
    simp [h, L.plus i j rfl, L.minus i j rfl]

include L in
theorem RealAxes.unpaired (hδ : 0 < δ) :
    ρ k ((O).leading (r + l)) = (orientUnit neg : ℂ) • b (.inr (.inr ⟨0, hδ⟩)) := by
  rw [L.size, OrthogonalWeightBasis.leading, dif_neg (lt_irrefl s), dif_pos hδ]
  change ρ k (B.rotateBasis _ _ _ _) = _
  rw [B.rotateBasis_apply]
  exact congrArg ((orientUnit neg : ℂ) • ·) (L.axis _)

end ClassicalFPP.SectionSix
