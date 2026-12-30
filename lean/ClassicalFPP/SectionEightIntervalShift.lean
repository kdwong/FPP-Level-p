import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.CompactChamberHalfSum

/-! The residual lowest weight in the actual lowest-type
correspondence has determinant exponent $t/2$. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n d : ℕ} {t : ℤ}

namespace DiagonalChamber

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP

/-- The shift by the noncompact radical removes the contribution
of both exterior rows. -/
theorem residual_lowest {ξ : Module.Dual ℂ D.h}
    (hξ : C.weight m = ξ + (Uᵢ).noncompactShift) (k : Fin d) :
    C.basis.repr ξ (L.index k) = (t : ℂ) / 2 := by
  have he := (Uᵢ).shifted_compact_weight_eq (C.weight m) ξ hξ
  rw [C.shifted_weight hm hp] at he
  have h := congrArg (fun y ↦ C.basis.repr y (L.index k)) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    T.residual_compact_rho,StarCoordinates.weight,realCoordinateWeightMap_coefficients,
    L.val_index,block] at h
  rw [map_nsmul,Finsupp.smul_apply,T.residual_rhoU,smul_zero,sub_zero] at h
  push_cast at h
  linear_combination h

theorem residual_noncompact_shift (k : Fin d) :
    C.basis.repr (Uᵢ).noncompactShift (L.index k) =
      ((m (L.index k) : ℂ) - t) / 2 := by
  have h := T.residual_lowest hD L hd hK hP
    (ξ := C.weight m - (Uᵢ).noncompactShift) (sub_add_cancel _ _).symm k
  rw [map_sub,Finsupp.sub_apply,StarCoordinates.weight,realCoordinateWeightMap_coefficients] at h
  push_cast at h
  linear_combination -h

end DiagonalChamber
end ClassicalFPP.SectionEight
