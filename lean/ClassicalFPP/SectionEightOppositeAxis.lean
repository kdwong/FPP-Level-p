import ClassicalFPP.SectionEightInducingAxis
import ClassicalFPP.SectionEightParabolicAxisTrace
import AlgebraicFPP.RealParabolicTrace
import ClassicalFPP.OrdinaryOppositeTrace
import ClassicalFPP.SectionEightWallStabilizer

/-! The trace relation for opposite characters on the split center and compact part of the Levi. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open scoped ComplexConjugate
variable (Γ : PairConjugation P.pairCoordinates)
  (hΓ : ∀ X, Γ.lie X = complexificationConjugation g X)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)

include hΓ hr in
theorem real_parabolic (X : 𝔤) (h : X ∈ q) : Γ.lie X ∈ q := by
  rw [hΓ]
  exact CartanPair.real_nonnegative (H) (C.real_splitElement hd hr) X h

def parabolicConjugate (hΓ : ∀ X, Γ.lie X = complexificationConjugation g X)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (Y : q) : q :=
  ⟨Γ.lie Y.val,C.real_parabolic hd Γ hΓ hr _ Y.property⟩

local notation "α" => C.inducingDifferential hd T hδ t x
local notation "β" => C.inducingDifferential hd T hδ t (-x)
local notation "hq" => C.real_parabolic hd Γ hΓ hr
local notation "τ₀" => C.parabolicConjugate hd Γ hΓ hr
local notation "Δ₀" => oppositeTraceDifference (H) Γ (hq) (α) (β)
variable (hs : ∀ D, conj (C.determinantTrace t (P.inclusion (Γ.coordinate.tangent D))) +
    C.determinantTrace t (P.inclusion D) = 0)

theorem opposite_axis (i : I) :
    (Δ₀) (C.parabolicAxis hd i) = 0 := by
  let Y := C.parabolicAxis hd i
  have he : (τ₀) Y = Y := Subtype.ext ((hΓ _).trans (hr i))
  have ht : LinearMap.trace ℂ (q) (ad ℂ (q) Y) =
      4 * (2 * (((r+1:ℕ):ℂ) - 1 - i.val) + 1/2 + δ) :=
    C.parabolic_axis_trace hd T hδ hr i
  change conj ((β) ((τ₀) Y)) + (α) Y - LinearMap.trace ℂ (q) (ad ℂ (q) Y) = 0
  rw [he,ht]
  unfold Y
  rw [C.inducing_axis,C.inducing_axis]
  simp only [shiftedExponent,Pi.neg_apply,Complex.ofReal_neg,map_add,map_mul,map_neg,
    map_sub,map_div₀,map_ofNat,map_natCast,map_one,Complex.conj_ofReal,Nat.cast_add,Nat.cast_one]
  ring

include hs in
theorem opposite_compact (Y : q) (hy : Y.val ∈ P.k) :
    (Δ₀) Y = 0 := by
  have ht : LinearMap.trace ℂ (q) (ad ℂ (q) Y) = 0 :=
    P.compact_parabolic_trace (H) (C.real_splitElement hd hr) Y hy
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hy
  obtain ⟨D,hD⟩ := hy
  change P.inclusion D = Y.val at hD
  have he : P.inclusion (Γ.coordinate.tangent D) = ((τ₀) Y).val :=
    (Γ.inclusion D).symm.trans (congrArg Γ.lie hD)
  have h₁ : ((τ₀) Y).val ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨_,he⟩
  have h₂ : Y.val ∈ P.k := by rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]; exact ⟨D,hD⟩
  change conj ((β) ((τ₀) Y)) + (α) Y - LinearMap.trace ℂ (q) (ad ℂ (q) Y) = 0
  rw [ht,sub_zero,C.inducing_compact hd T hδ t (-x) _ h₁,C.inducing_compact hd T hδ t x _ h₂,
    ← he,← hD]
  exact hs D

end ClassicalFPP.SectionEight.StarCoordinates
