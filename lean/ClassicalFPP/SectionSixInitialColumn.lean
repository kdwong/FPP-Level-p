import ClassicalFPP.SectionSixSmallRotations
import ClassicalFPP.SectionSixExterior
import ClassicalFPP.SectionSixSaturatedTensor

/-! The highest tensor of the original column, before changing its height. -/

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

variable {lam : Weight s}

/-- The original weight on the smaller row has positive last sign. -/
theorem original_shape (shape : R.HasShape lam u ε δ) :
    (fun i ↦ (lam i : ℤ)) = R.shapeWeight R.odd.card s δ false := by
  funext i
  rw [shapeWeight]
  split_ifs with hi hj
  · rw [shape.planes ⟨i.val, hi⟩ i rfl]
  · rw [shape.ones i (not_lt.mp hi) hj]
    simp [endSign]
  rw [shape.zeros i (not_lt.mp hj)]
  simp

theorem original_column_ne_zero {B : OrthogonalWeightBasis (Z.conjugate P 1)
    (fun i ↦ e (.inr i)) δ false} {v : Fin R.odd.card → (Fin R.f → ℂ)}
    (hl : R.height ≤ s) (h : Aligned B v) :
    R.filledTensor R.furtherPlanes R.odd.card (exteriorPower.ιMulti ℂ R.odd.card v) ≠ 0 := by
  let f := R.filledTensor R.furtherPlanes R.odd.card
  have hi : Function.Injective f := R.filledTensor_injective R.furtherPlanes_ne_zero _
  intro hz
  have he : exteriorPower.ιMulti ℂ R.odd.card v = 0 := hi (hz.trans (map_zero f).symm)
  have h₁ := congrArg (exteriorPower.map R.odd.card R.includeLines) he
  rw [exteriorPower.map_apply_ιMulti, map_zero] at h₁
  unfold height at hl
  let j : Fin R.odd.card → VectorIndex s δ := fun i ↦ .inl ⟨R.r + i.val, by omega⟩
  have hj : Function.Injective j := by
    intro i k hik
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Sum.inl.inj hik)))
  have h₂ : R.includeLines ∘ v = fun i ↦ B.b (j i) := by
    funext i
    exact (h.lines i).trans (B.leading_at ⟨R.r + i.val, by omega⟩)
  rw [h₂] at h₁
  exact exterior_basis_product_ne_zero B.b j hj h₁

/-- The positive isotropic vectors of the real axes complete the
original column. The first r plane vectors and the remaining columns
are unchanged. -/
theorem SmallRowAxes.original (C : SmallRowAxes e α Z δ)
    (Q : OrthogonalForm β) (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (ord : RowOrder D.positiveElement (fun i ↦ e (.inr i)))
    (hf : 0 < R.f) (hl : R.height ≤ s) :
    ∃ v : Fin R.odd.card → (Fin R.f → ℂ),
      Aligned (C.B.oriented Q hs ord 1 false (orientUnit false)) v := by
  have hd := C.dim
  have he := C.real.size
  unfold height at hl
  let q : Fin R.odd.card → Fin C.l := fun i ↦ ⟨i.val, by omega⟩
  let b₀ := Pi.basisFun ℂ (Fin R.f)
  refine ⟨fun i ↦ polar (b₀ ∘ C.a) (q i) false, ?_, ?_⟩
  · intro i
    let j : Fin s := ⟨i.val, by omega⟩
    have hh := C.real.initial Q hs ord 1 false j (by dsimp [j]; omega) (by omega)
    rw [map_one, Module.End.one_apply, C.planes i j rfl] at hh
    exact hh.symm
  intro i
  have hh := C.real.pair Q hs ord 1 false (q i)
  rw [map_one, Module.End.one_apply] at hh
  refine Eq.trans ?_ hh.symm
  simp [polar, reflectVector, endpoint, b₀, -Pi.basisFun_apply, includeLines_basis, realVector]

end IntegralDatum
end ClassicalFPP.SectionSix
