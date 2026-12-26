import ClassicalFPP.SectionSixColumnFrame
import ClassicalFPP.SectionSixOrientedProjection

/-! Highest weights of all constituents of the changed orthogonal column. -/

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

/-- Orthogonal weight coordinates of the two defining representations.
The first vectors of the large bases span the defining representation
when the small flag has been chosen. -/
structure WeightCoordinates
    (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (α : Representation ℂ K R.LargeSpace) (β : Representation ℂ K R.SmallSpace)
    (ε δ : ℕ) where
  large : RationalAction κ α
  small : RationalAction κ β
  left : RowOrder D.positiveElement (fun i ↦ e (.inl i))
  right : RowOrder D.positiveElement (fun i ↦ e (.inr i))
  frames : ∀ (n : ℕ), 2 * n ≤ R.f + 1 → ∀ (p : AxisPairs R.f n) (t : Fin n → Bool),
    Submodule.span ℂ (Set.range (fun B : ColumnFrame e large small ε δ (p.vectors t) ↦
      B.large.leading 0)) = ⊤

namespace WeightCoordinates

variable (C : WeightCoordinates e κ α β ε δ)
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include C in
theorem semisimple (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a) (n : ℕ) :
    IsSemisimpleRepresentation (α.tprod (R.columnRepresentation β n)) :=
  column_semisimple (κ := κ) (Y := 0) n hc
    (orbit_zero κ C.large.action C.large.atPoint)
    (orbit_zero κ C.small.action C.small.atPoint)

local notation "π" => α.tprod (R.columnRepresentation β n)
local notation "E" => R.LargeSpace ⊗[ℂ] R.ColumnSpace n

omit [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] in
include C in
theorem oriented {τ : CompactType A} (F : (π).IntertwiningMap (typeAt κ τ))
    (hn : 2 * n ≤ R.f + 1) (p : AxisPairs R.f n) (t : Fin n → Bool)
    (h : ∃ x, F (R.jointTensor n x (exteriorPower.ιMulti ℂ n (p.vectors t))) ≠ 0) :
    ∃ B : ColumnFrame e C.large C.small ε δ (p.vectors t), F B.vector ≠ 0 := by
  let L := F.toLinearMap.comp ((R.jointTensor n).flip (exteriorPower.ιMulti ℂ n (p.vectors t)))
  obtain ⟨x, hx⟩ := h
  by_contra! hz
  have hle : ⊤ ≤ LinearMap.ker L := by
    rw [← C.frames n hn p t]
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact hz B
  exact hx (hle (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ R.LargeSpace)))

include C in
theorem highest {τ : CompactType A} (S : Subrepresentation (π))
    (hS : S = generated (π) (fun p : R.LargeSpace × (⋀[ℂ]^n (Fin R.f → ℂ)) ↦
      R.jointTensor n p.1 p.2))
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hn : 2 * n ≤ R.f + 1) (hs : R.r ≤ s) (he : δ = 0 → R.r < s)
    (ho : Occurs (V := ↥S.toSubmodule) (typeAt κ τ) S.toRepresentation) :
    ∃ b c, D.IsHighestWeight τ
      (signedRows e (vectorWeight u ε b) (R.shapeWeight n s δ c)) := by
  let _ : IsIrreducible (typeAt κ τ) := restriction_irreducible κ hsep τ.action τ.simple
  let _ : IsSemisimpleRepresentation (π) := C.semisimple hc n
  obtain ⟨F, p, t, h⟩ := oriented_projection (V := E) (W := Fin τ.dim → ℂ)
    (U := R.LargeSpace) (f := R.f) (n := n) (ρ := π) (τ := typeAt κ τ) (R.jointTensor n) S hS ho
  obtain ⟨B, hB⟩ := C.oriented (τ := τ) F hn p t h
  exact ⟨B.left, B.right, B.highest F hB hsep hs he C.left C.right⟩

end WeightCoordinates

namespace Column
variable {I : Finset (Fin R.f)} (T : R.Column I)

theorem degree_bound : 2 * T.op.degree R.odd.card ≤ R.f + 1 := by
  have h := R.odd_bound
  cases he : T.op with
  | contract => simp only [Operation.degree]; omega
  | insert => have := (T.insertion he).2.1; simp only [Operation.degree]; omega

variable {a : ℕ} {μ : Weight a} {lam : Weight s}
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {D' : CompactWeightData P}
  {e' : Basis (Fin (zeroLength μ) ⊕ Fin s) ℂ (Dual ℂ D'.h)}

local notation "n₁" => T.op.degree R.odd.card
local notation "π₁" => α.tprod (R.columnRepresentation β (n₁))

/-- Every constituent of the compact span of the filled column gives
one of the permitted changes, including the unchanged odd constituent. -/
theorem highest_weights (C : WeightCoordinates e' κ α β ε δ)
    (hμ : Antitone μ) (shape : R.HasShape lam (zeroLength μ) ε δ)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (S : Subrepresentation (π₁))
    (hS : S = T.targetSpan α β (R.furtherAction β) R.furtherPlanes)
    {τ : CompactType A}
    (ho : Occurs (V := ↥S.toSubmodule) (typeAt κ τ) S.toRepresentation) :
    ∃ w w', T.Weights (tailWeight μ (SectionFive.zeroLength_le μ)) lam ε δ w w' ∧
      D'.IsHighestWeight τ (signedRows e' w w') := by
  have hf := T.i.isLt
  have hsm := shape.small
  unfold IntegralDatum.c at hsm
  obtain ⟨b, d, hw⟩ := C.highest (τ := τ) (n := n₁) S hS hsep hc T.degree_bound
    (by omega) (by omega) ho
  exact ⟨_, _, T.signed_weights shape hμ rfl hε hδ b d, hw⟩

end Column
end IntegralDatum
end ClassicalFPP.SectionSix
