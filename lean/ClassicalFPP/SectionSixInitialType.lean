import ClassicalFPP.SectionSixCompactHighest
import ClassicalFPP.SectionSixInitialColumn
import ClassicalFPP.SectionSixRationalColumns

/-! The compact highest type in the original exterior tensors. -/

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

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {lam : Weight s}
  {ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace}

local notation "lap" => (compactTangentEquiv P).symm
local notation "Wcol" => R.ColumnSpace R.odd.card

theorem SmallRowAxes.original_type (C : SmallRowAxes e α Z δ)
    (Q : OrthogonalForm β)
    (hr : ρ = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) Z.action)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (ord : RowOrder D.positiveElement (S₀))
    (hf : 0 < R.f) (shape : R.HasShape lam u ε δ) :
    ∃ U : CompactType A,
      D.IsHighestWeight U (integralRows e 0 lam) ∧
      Occurs (V := Wcol) (pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Fin U.dim → ℂ) U.action) (R.columnRepresentation ρ R.odd.card) := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun x y h ↦ hs x y fun _ ↦ h _
  obtain ⟨c, he⟩ := R.rational_columns hA R.odd.card Z.action
  have hβ : β = (pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) Z.action).comp κ :=
    MonoidHom.ext Z.atPoint
  have he' (k) : pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Wcol) c (κ k) =
      R.columnRepresentation β R.odd.card k := by
    rw [he, hβ]
    rfl
  obtain ⟨v, hv⟩ := C.original Q hs ord hf (by have := shape.length; omega)
  let w := R.filledTensor R.furtherPlanes R.odd.card (exteriorPower.ιMulti ℂ R.odd.card v)
  have hw : w ≠ 0 := original_column_ne_zero (e := e) (Z := Z) (by have := shape.length; omega) hv
  have hd (Y : P.k) (x : R.SmallSpace) : HasRegularDifferential κ ((lap) Y)
      (fun k ↦ β k x) (Z.conjugate P 1 Y x) := by
    have h := Z.differential 1 Y x
    have hb : β.comp (rotate 1) = β := MonoidHom.ext (fun k ↦ by
      change β ((1 : K)⁻¹ * k * 1) = β k
      simp)
    rwa [hb] at h
  have hdiag (T : D.h) : HasRegularDifferential κ ((lap) T.val)
      (fun k ↦ pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Wcol) c (κ k) w)
      (integralRows e 0 lam T • w) := by
    have hsize := C.real.size
    have hc' := C.dim
    obtain ⟨hp, hl⟩ := hv.cartan (by omega) (by omega) T
    have h := hl.weight (κ := κ) (ρ := β) hp (hd T.val)
    rw [integralRows, original_shape shape, signedRows_eval]
    simp only [he', Pi.zero_apply, Nat.cast_zero, Int.cast_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [R.shapeWeight_eval R.odd.card δ false (fun i ↦ e (.inr i) T)]
    exact h
  have hpos (Y : positiveRootSubalgebra D.h D.positiveElement) :
      HasRegularDifferential κ ((lap) Y.val)
        (fun k ↦ pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Wcol) c (κ k) w) 0 := by
    obtain ⟨hp, hl⟩ := hv.positive ord Y
    have h := hl.weight (κ := κ) (ρ := β) hp (hd Y.val)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_smul] at h
    simp only [he']
    exact h
  obtain ⟨U, hU, ho⟩ := compact_type_of_highest (V := Wcol) (D := D) κ hs hc c w hw hdiag hpos
  refine ⟨U, hU, ?_⟩
  rw [hr, ← he]
  exact (compactType_occurs_iff_point_occurs (W := Wcol) (MonoidHom.id _) hA U c).mp ho

end IntegralDatum
end ClassicalFPP.SectionSix
