import ClassicalFPP.SectionSixRealAxes
import ClassicalFPP.SectionSixPairOrder

/-! Rotations of the real axes in the smaller compact factor. -/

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

def realVector (R : IntegralDatum) (i : Fin R.f) : R.SmallSpace :=
  Pi.basisFun ℂ _ (R.realAxis i)

/-- On the small row the given planes precede the real axes.
All rotations of the latter are available with the given planes fixed. -/
structure SmallRowAxes (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (α : Representation ℂ K R.LargeSpace) (Z : RationalAction κ β) (δ : ℕ) where
  B : RowBasis P (fun i ↦ e (.inr i)) δ Z
  planes : ∀ (i : Fin R.r) (j : Fin s), j.val = i.val → B.b (.inl j) = R.isotropicBasis i
  l : ℕ
  a : VectorIndex l δ ≃ Fin R.f
  real : RealAxes B R.r (R.realVector ∘ a)
  rotations : HasRotations β R.realVector
    (fun k ↦ α k = 1 ∧ ∀ i, β k (R.isotropicBasis i) = R.isotropicBasis i)

namespace SmallRowAxes
variable (C : SmallRowAxes e α Z δ)

theorem dim : 2 * C.l + δ = R.f := by
  have he := Fintype.card_congr C.a
  simp only [VectorIndex, Fintype.card_sum, Fintype.card_fin] at he
  omega

theorem align
    (Q : OrthogonalForm β) (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (ord : RowOrder D.positiveElement (S₀)) (hδ : δ ≤ 1)
    (hf : 0 < R.f) (hn : 2 * n ≤ R.f + 1) (p : AxisPairs R.f n) (t : Fin n → Bool) :
    ∃ (k : K) (neg : Bool), α k = 1 ∧
      ∀ k', β k' = β k →
        Aligned (C.B.oriented Q hs ord k' neg (orientUnit neg)) (p.vectors t) := by
  have hd := C.dim
  obtain ⟨π, hπ, hlast⟩ := p.permutation C.a hd hδ hn
  let w : Fin C.l → Bool := fun j ↦ if h : j.val < n then !t ⟨j.val, h⟩ else false
  obtain ⟨k, neg, ⟨hk, hv⟩, hpair, hz⟩ := C.rotations.polarize C.a (by omega) π w
  refine ⟨k, neg, hk, fun k' hk' ↦ ?_⟩
  constructor
  · intro i
    have hsize := C.real.size
    let j : Fin s := ⟨i.val, by omega⟩
    apply (compactEquiv β k').injective
    change β k' _ = β k' _
    rw [show i.val = j.val from rfl, C.real.initial Q hs ord k' neg j (by dsimp [j]; omega)
      (by omega), C.planes i j rfl, hk', hv]
  intro i
  apply (compactEquiv β k').injective
  change β k' _ = β k' _
  by_cases hi : i.val < C.l
  · let j : Fin C.l := ⟨i.val, hi⟩
    obtain ⟨hx, hy⟩ := hπ i j rfl
    have hiy : i.val < R.f - n := by omega
    have he : R.includeLines (p.vectors t i) = polar (R.realVector ∘ π ∘ C.a) j (w j) := by
      have hw : w j = !t i := dif_pos i.isLt
      rw [polar, hw]
      simp only [Function.comp_apply, hx, hy hiy, AxisPairs.vectors, AxisPairs.initial,
        AxisPairs.companion, dif_pos hiy]
      cases t i <;> simp [-Pi.basisFun_apply, includeLines_basis, realVector, reflectVector, sub_eq_add_neg]
    rw [he, show i.val = j.val from rfl, C.real.pair Q hs ord k' neg j, hk', hpair]
  have hi' : i.val = C.l := by omega
  have hp : 0 < δ := by omega
  have he : R.includeLines (p.vectors t i) =
      R.realVector (π (C.a (.inr (.inr ⟨0, hp⟩)))) := by
    rw [hlast i hp hi']
    simp [AxisPairs.vectors, AxisPairs.initial, AxisPairs.companion,
      show ¬i.val < R.f - n by omega, -Pi.basisFun_apply, includeLines_basis, realVector]
  rw [he, hi', C.real.unpaired Q hs ord k' neg hp, hk']
  exact hz hp

end SmallRowAxes
end IntegralDatum
end ClassicalFPP.SectionSix
