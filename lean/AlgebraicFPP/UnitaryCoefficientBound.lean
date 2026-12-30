import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCoefficientWeight

/-! The highest weight bounds every nonzero entry on the dual highest line. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}

theorem CompactCoefficients.bound (h : C.CompactCoefficients τ σ b)
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y)
    {y : Vᶜ σ} (hy : C.HighestLine σ ν y)
    (i j : I) (he : ∀ a : (I) → ℂ, (∑ k, ν.matrixEntry k * a k) =
      (∑ k, μ.matrixEntry k * a k) + (a i - a j))
    (u v : I) (hn : ∃ z, φ (b u v z) ≠ 0)
    (r : (I) → ℝ) (hr : ∀ k l, row p q k = row p q l → k < l → r l < r k) :
    r u - r v ≤ r i - r j := by
  let a := fun k ↦ (r k : ℂ)
  obtain ⟨D,hD⟩ := C.diagonal_lift a
  have hh : ∀ k l, row p q k = row p q l → r k = r l →
      ν.matrixEntry k = ν.matrixEntry l := by
    intro k l hkl e
    rcases lt_trichotomy k l with h|h|h
    · exact ((hr k l hkl h).ne e.symm).elim
    · rw [h]
    exact ((hr l k hkl.symm h).ne e).elim
  have ht := hy.grade r D hD (fun k l e f ↦ (hr k l e f).le) hh
  obtain ⟨z,hz⟩ := hn
  have hs := functional_bound ht (φ.comp (b u v))
    ((∑ k, μ.matrixEntry k * a k) + (a u - a v))
    (h.diagonal_functional hl D a hD u v) (y := z) hz
  change _ ≤ (∑ k, ν.matrixEntry k * a k).re at hs
  rw [he,Complex.add_re,Complex.add_re,add_le_add_iff_left] at hs
  simpa only [a,Complex.sub_re,Complex.ofReal_re] using hs

theorem CompactCoefficients.weak_bound (h : C.CompactCoefficients τ σ b)
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y)
    {y : Vᶜ σ} (hy : C.HighestLine σ ν y)
    (i j : I) (he : ∀ a : (I) → ℂ, (∑ k, ν.matrixEntry k * a k) =
      (∑ k, μ.matrixEntry k * a k) + (a i - a j))
    (u v : I) (hn : ∃ z, φ (b u v z) ≠ 0)
    (r : (I) → ℝ) (hr : ∀ k l, row p q k = row p q l → k < l → r l ≤ r k) :
    r u - r v ≤ r i - r j := by
  by_contra! he'
  obtain ⟨t,ht,he''⟩ : ∃ t : ℝ, 0 < t ∧
      (u.val : ℝ) - v.val - i.val + j.val < t * ((r u - r v) - (r i - r j)) := by
    let a := (u.val : ℝ) - v.val - i.val + j.val
    let m := (r u - r v) - (r i - r j)
    have hm : 0 < m := sub_pos.mpr he'
    refine ⟨(|a|+1) / m,by positivity,?_⟩
    change a < (|a|+1) / m * m
    rw [div_mul_cancel₀ _ hm.ne']
    linarith [le_abs_self a]
  have he₁ := h.bound hl hy i j he u v hn (fun k ↦ t * r k - k.val) (by
    intro k l e hkl
    have hlk : (k.val : ℝ) < l.val := Nat.cast_lt.mpr hkl
    linarith only [hlk,mul_le_mul_of_nonneg_left (hr k l e hkl) ht.le])
  nlinarith only [he₁,he'']

end UnitaryMatrixCoordinates

end ClassicalFPP
