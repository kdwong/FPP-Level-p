import SharedGK.Modules.Basic
import AlgebraicFPP.StarKernelColumns
import AlgebraicFPP.CompactPointTensor

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

variable (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin n → ℂ))
    (hp : atPoint p c = LinearMap.id)
    (hc : ∀ X, P.compactRationalAction c X = (C.upperBlock X).toLin')
    (hD : D.HasKillingNorm)

include hp hc hD in
/-- A weakly decreasing nonnegative integral weight is a sum of
initial column weights. The realization by tensor products remains
trivial on the kernel of the defining representation. -/
theorem natural_point_weight (f : Fin n → ℕ) (hf : Antitone f)
    (μ : Λ) (hμ : ∀ i, μ (C.axes i) = (f i : ℂ)) :
    D.PointWeight hA p μ 1 := by
  suffices ∀ k : ℕ, ∀ g : Fin n → ℕ, Antitone g → (∀ i, g i ≤ k) →
      ∀ ν : Λ, (∀ i, ν (C.axes i) = (g i : ℂ)) → D.PointWeight hA p ν 1 by
    exact this (Finset.univ.sup f) f hf
      (fun i ↦ Finset.le_sup (f := f) (Finset.mem_univ i)) μ hμ
  intro k
  induction k with
  | zero =>
    intro g hg hb ν hv
    have h : ν = C.minorWeight ∅ := by
      apply C.axes.ext
      intro i
      rw [hv,Nat.eq_zero_of_le_zero (hb i),C.minorWeight_axes]
      simp
    rw [h]
    exact C.minor_point_weight hA p c hp hc hD ∅ (by simp)
  | succ k ih =>
    intro g hg hb ν hv
    let σ := Finset.univ.filter fun i ↦ 0 < g i
    have hs (i : Fin n) : i ∈ σ ↔ 0 < g i := by simp [σ]
    have hw := C.minor_point_weight hA p c hp hc hD σ (by
      intro i j hij hj
      exact (hs i).mpr (lt_of_lt_of_le ((hs j).mp hj) (hg hij)))
    have hw' : D.PointWeight hA p (ν - C.minorWeight σ) 1 := by
      refine ih (fun i ↦ g i - 1) (fun i j hij ↦ Nat.sub_le_sub_right (hg hij) 1)
        (fun i ↦ Nat.sub_le_iff_le_add.mpr (hb i)) _ ?_
      intro i
      simp only [LinearMap.sub_apply,hv,C.minorWeight_axes,hs]
      by_cases hi : 0 < g i
      · rw [if_pos hi,Nat.cast_sub hi,Nat.cast_one]
      · simp [Nat.eq_zero_of_not_pos hi]
    simpa only [sub_add_cancel,one_mul] using PointWeight.add D hA hw' hw

end ClassicalFPP.SectionEight.StarCoordinates
