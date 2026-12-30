import SharedGK.Modules.Basic
import AlgebraicFPP.StarKernelPartitions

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
/-- Doubling removes the half-integral compact weight. A common determinant
twist makes all its entries nonnegative. -/
theorem doubled_point_weight
    (T : CompactTorusMap D C.axes 2) (δ : CompactType A)
    {μ : Λ} (hμ : D.IsHighestWeight δ μ) :
    ∃ ν : Λ, D.PointWeight hA p ν 1 ∧ D.PointWeight hA p (μ + μ + ν) 1 := by
  obtain ⟨m,hm,_,rfl⟩ := C.highest_weight T hD hμ
  let r := Finset.univ.sup fun i ↦ (-m i).toNat
  have hr (i : Fin n) : 0 ≤ m i + (r : ℤ) := by
    have hi : (-m i).toNat ≤ r := Finset.le_sup (f := fun j ↦ (-m j).toNat)
      (Finset.mem_univ i)
    omega
  let f (i : Fin n) := (m i + (r : ℤ)).toNat
  have hf : Antitone f := by
    intro i j hij
    exact Int.toNat_le_toNat (add_le_add_left (hm hij) _)
  let ν : Λ := (r : ℂ) • C.minorWeight Finset.univ
  have hv (i : Fin n) : ν (C.axes i) = (r : ℂ) := by
    simp only [ν,LinearMap.smul_apply,C.minorWeight_axes,Finset.mem_univ,if_true,smul_eq_mul,mul_one]
  refine ⟨ν,C.natural_point_weight hA p c hp hc hD (fun _ ↦ r) (fun _ _ _ ↦ le_rfl)
    ν hv, C.natural_point_weight hA p c hp hc hD f hf _ ?_⟩
  intro i
  have hi : (f i : ℂ) = (m i : ℂ) + (r : ℂ) := by
    exact_mod_cast (Int.toNat_of_nonneg (hr i) : (f i : ℤ) = m i + (r : ℤ))
  rw [LinearMap.add_apply,LinearMap.add_apply,hv,C.weight_axes,hi]
  ring

end ClassicalFPP.SectionEight.StarCoordinates
