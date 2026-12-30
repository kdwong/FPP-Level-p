import ClassicalFPP.SectionEightCoveringTorus
import AlgebraicFPP.StarKernelPartitions
import AlgebraicFPP.CompactPointComparison

/-! The integral part of a compact weight on a covering group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule Representations CompactWeightData WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} [P.pairCoordinates.Presentation]
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
  (hD : D.HasKillingNorm)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "Λ" => Module.Dual ℂ D.h

include hD in
/-- After the same integral determinant twist, a highest weight and
its integral part are separated by the constant parity weight. -/
theorem integral_part_at_kernel
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : pointRepresentation p.action k = 1)
    {m : Fin n → ℤ} {e : ℤ} (hm : Antitone m) (he : ∀ i, m i % 2 = e)
    {z : ℂ} (hw : D.PointWeight hA k.ofConv (C.weight m) z) :
    ∃ ν : Λ, D.PointWeight hA k.ofConv ν 1 ∧
      D.PointWeight hA k.ofConv (ν + C.weight (fun _ ↦ e)) z := by
  let r := Finset.univ.sup fun i ↦ (-(m i / 2)).toNat
  have hr (i : Fin n) : 0 ≤ m i / 2 + (r : ℤ) := by
    have hi : (-(m i / 2)).toNat ≤ r := Finset.le_sup
      (f := fun j ↦ (-(m j / 2)).toNat) (Finset.mem_univ i)
    omega
  let f (i : Fin n) := (m i / 2 + (r : ℤ)).toNat
  have hf : Antitone f := by
    intro i j hij
    apply Int.toNat_le_toNat
    have h := hm hij
    omega
  let χ : Λ := (r : ℂ) • C.minorWeight Finset.univ
  have hχ (i : Fin n) : χ (C.axes i) = (r : ℂ) := by
    simp only [χ,LinearMap.smul_apply,C.minorWeight_axes,Finset.mem_univ,if_true,smul_eq_mul,mul_one]
  have hc := C.upperBlock_action p.action p.differential
  have h₁ := C.natural_point_weight hA k.ofConv p.action hk hc hD
    (fun _ ↦ r) (fun _ _ _ ↦ le_rfl) χ hχ
  refine ⟨C.weight m + χ - C.weight (fun _ ↦ e),
    C.natural_point_weight hA k.ofConv p.action hk hc hD f hf _ ?_,?_⟩
  · intro i
    have hi : (f i : ℂ) = ((m i / 2 : ℤ) : ℂ) + (r : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg (hr i) : (f i : ℤ) = m i / 2 + (r : ℤ))
    have hm' : (m i : ℂ) = 2 * ((m i / 2 : ℤ) : ℂ) + (e : ℂ) := by
      have h := he i
      exact_mod_cast (show m i = 2 * (m i / 2) + e by omega)
    rw [LinearMap.sub_apply,LinearMap.add_apply,hχ,C.weight_axes,C.weight_axes,hi,hm']
    ring
  simpa only [sub_add_cancel,mul_one] using PointWeight.add D hA hw h₁

end StarCoordinates

end ClassicalFPP.SectionEight
