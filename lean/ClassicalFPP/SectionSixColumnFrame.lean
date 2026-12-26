import ClassicalFPP.SectionSixLeadingAxes
import ClassicalFPP.SectionSixAxisForms
import ClassicalFPP.SectionSixRationalAction

/-! The weight of an oriented tensor in the original compact Cartan. -/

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
variable {s u ε δ n : ℕ} {R : IntegralDatum} {D : CompactWeightData P}
  {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {X : RationalAction κ α} {Z : RationalAction κ β}
  {v : Fin n → (Fin R.f → ℂ)}

local notation "L₀" => (fun i ↦ e (.inl i))
local notation "S₀" => (fun i ↦ e (.inr i))

/-- An orthogonal weight basis in each row, after one compact rotation.
The first vectors in the second row are the prescribed plane vectors,
followed by the given isotropic pairs and possibly an unpaired axis. -/
structure ColumnFrame (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (X : RationalAction κ α) (Z : RationalAction κ β) (ε δ : ℕ)
    (v : Fin n → (Fin R.f → ℂ)) where
  k : K
  left : Bool
  right : Bool
  large : OrthogonalWeightBasis (X.conjugate P k) (fun i ↦ e (.inl i)) ε left
  small : OrthogonalWeightBasis (Z.conjugate P k) (fun i ↦ e (.inr i)) δ right
  axes : Aligned small v

namespace ColumnFrame
variable (B : ColumnFrame e X Z ε δ v)

def vector : R.LargeSpace ⊗[ℂ] R.ColumnSpace n :=
  B.large.leading 0 ⊗ₜ[ℂ] R.filledTensor R.furtherPlanes n (exteriorPower.ιMulti ℂ n v)

def weight : Dual ℂ D.h :=
  signedRows e (vectorWeight u ε B.left) (R.shapeWeight n s δ B.right)

local notation "E" => R.LargeSpace ⊗[ℂ] R.ColumnSpace n
local notation "π" => α.tprod (R.columnRepresentation β n)
local notation "π₀" => α.comp (rotate B.k)
local notation "σ₀" => β.comp (rotate B.k)
local notation "lap" => (compactTangentEquiv P).symm

private theorem differential (Y : P.k) (b : ℂ) (a : Fin R.r → ℂ) (z : Fin n → ℂ)
    (hb : X.conjugate P B.k Y (B.large.leading 0) = b • B.large.leading 0)
    (ha : PlaneFlag (Z.conjugate P B.k Y) a) (hz : LineFlag (Z.conjugate P B.k Y) v z) :
    HasRegularDifferential κ ((lap) Y) (fun l ↦ ((π).comp (rotate B.k)) l B.vector)
      ((b + ((∑ i, z i) + ∑ i, (R.l i : ℂ) * a i)) • B.vector) := by
  have hl := X.differential B.k Y (B.large.leading 0)
  rw [hb] at hl
  have hr := hz.weight (κ := κ) (ρ := σ₀) (Y := (lap) Y) ha (Z.differential B.k Y)
  have hu := HasRegularDifferential.tensor_weight (V := R.LargeSpace) (W := R.ColumnSpace n)
    (ρ := π₀) (σ := R.columnRepresentation (σ₀) n) (v := B.large.leading 0)
    (w := R.filledTensor R.furtherPlanes n (exteriorPower.ιMulti ℂ n v)) hl hr
  exact hu

theorem cartan (hs : R.r ≤ s) (he : δ = 0 → R.r < s) (T : D.h) :
    HasRegularDifferential κ ((lap) T.val) (fun l ↦ ((π).comp (rotate B.k)) l B.vector)
      (B.weight T • B.vector) := by
  obtain ⟨hp, hl⟩ := B.axes.cartan hs he T
  rw [weight, signedRows_eval, vectorWeight_eval (fun i ↦ e (.inl i) T),
    shapeWeight_eval R n δ B.right (fun i ↦ e (.inr i) T)]
  exact B.differential _ _ _ _ (B.large.leading_diagonal T 0) hp hl

theorem positive (hx : RowOrder D.positiveElement (L₀)) (hz : RowOrder D.positiveElement (S₀))
    (Y : positiveRootSubalgebra D.h D.positiveElement) :
    HasRegularDifferential κ ((lap) Y.val) (fun l ↦ ((π).comp (rotate B.k)) l B.vector)
      ((0 : ℂ) • B.vector) := by
  obtain ⟨hp, hl⟩ := B.axes.positive hz Y
  have hd := B.differential Y.val 0 0 0
    ((B.large.leading_zero hx Y).trans (zero_smul ℂ _).symm) hp hl
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hd
  exact hd

theorem highest {τ : CompactType A} (F : (π).IntertwiningMap (typeAt κ τ))
    (hn : F B.vector ≠ 0)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hs : R.r ≤ s) (he : δ = 0 → R.r < s)
    (hx : RowOrder D.positiveElement (L₀)) (hz : RowOrder D.positiveElement (S₀)) :
    D.IsHighestWeight τ B.weight := by
  rw [isHighestWeight_iff_compactRationalLieAction]
  refine ⟨typeAt κ τ B.k (F B.vector), ?_, ?_, ?_⟩
  · intro he
    apply hn
    exact (compactEquiv (typeAt κ τ) B.k).injective (he.trans (map_zero _).symm)
  · intro T
    exact projected_differential (ρ := π) (τ := τ) (v := B.vector) B.k hsep F T.val
      (B.cartan hs he T)
  · intro Y
    exact (projected_differential (ρ := π) (τ := τ) (v := B.vector) B.k hsep F Y.val
      (B.positive hx hz Y)).trans (zero_smul ℂ _)

end ColumnFrame
end IntegralDatum
end ClassicalFPP.SectionSix
