import ClassicalFPP.SectionSixSmallRotations
import ClassicalFPP.SectionSixLargeRotations
import ClassicalFPP.SectionSixWeightCoordinates

/-! Simultaneous compact frames with a prescribed small isotropic flag. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

namespace IntegralDatum
variable {s u ε δ n l : ℕ} {R : IntegralDatum} {D : CompactWeightData P}
  {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {X : RationalAction κ α} {Z : RationalAction κ β}
  {v : Fin n → (Fin R.f → ℂ)}

local notation "L₀" => (fun i ↦ e (.inl i))
local notation "S₀" => (fun i ↦ e (.inr i))

open VectorIndex

/-- Obtain all the oriented frames used in the change of column
from a single diagonal basis and the real rotations of each factor. -/
def coordinatesOfAxes (X : RationalAction κ α) (Z : RationalAction κ β)
    (left : RowOrder D.positiveElement (fun i ↦ e (.inl i)))
    (right : RowOrder D.positiveElement (fun i ↦ e (.inr i)))
    (large : LargeRowAxes e X β ε) (small : SmallRowAxes e α Z δ)
    (hβ : ∀ k x y, R.smallForm (β k x) (β k y) = R.smallForm x y)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hf : 0 < R.f) :
    WeightCoordinates e κ α β ε δ where
  large := X
  small := Z
  left := left
  right := right
  frames := by
    intro n hn p t
    let Q := smallOrthogonal hβ
    obtain ⟨k₀, c, hk₀, ha⟩ := small.align Q hs right hδ hf hn p t
    apply top_unique
    refine large.span hs left hε k₀ hk₀ _ ?_
    intro k hk d
    have he : β (k₀ * k) = β k₀ := by rw [map_mul, hk, mul_one]
    let F : ColumnFrame e X Z ε δ (p.vectors t) :=
      ⟨k₀ * k, d, c, large.B.oriented large.form hs left (k₀ * k) d (orientUnit d),
        small.B.oriented Q hs right (k₀ * k) c (orientUnit c), ha _ he⟩
    exact Submodule.subset_span ⟨F, rfl⟩

end IntegralDatum
end ClassicalFPP.SectionSix
