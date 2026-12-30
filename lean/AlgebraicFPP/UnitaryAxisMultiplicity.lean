import AlgebraicFPP.UnitaryAxisCounit

/-! The angular line in the initial eigenspace has multiplicity one. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (v : Y) (f : Y →ₗ[ℂ] ℂ)
open SpectralPolynomial.MatrixUnit

namespace AngularCounit

variable {Q ρ} {Z : Representations.{0} Q.leviPair} {ε : Y →ₗ[ℂ] Z.V}
  {H : g} {s : ℂ} (h : Q.AngularCounit ρ Z ε H s)
include h

theorem proportional (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    (T : AlgebraicGroupLieAlgebra ℂ B) (hT : Q.ambientPair.inclusion T = H)
    (hv : ε v ≠ 0) (hv' : ρ H v = s • v) (ha : Q.AngularEigen ρ v) :
    ∀ x, Q.AngularEigen ρ x → ∃ c : ℂ, x = c • v := by
  intro x hx
  let χ (z : Q.levi) := d.angularTrace 0 (C.lie z.val)
  have ec (y) (hy : Q.AngularEigen ρ y) : Z.CompactEigen χ (ε y) := by
    intro z hz
    have e := h.equivariant z y
    rw [hy z hz,map_smul,add_smul] at e
    exact (add_right_cancel e).symm
  obtain ⟨c,hc⟩ := Q.principal_eigen_proportional hd hZ _ _ hv (ec v ha) (ec x hx)
  have hn : v ≠ 0 := fun e ↦ hv (by rw [e,map_zero])
  let z := Q.leviPair.inclusion T
  have hz : z.val = H := (DFunLike.congr_fun Q.levi_inclusion.1 T).trans hT
  have he (y) (hy : Q.AngularEigen ρ y) :
      ρ H y = (χ z + Q.axisTwist z) • y := by
    rw [← hz]
    exact hy z ⟨T,rfl⟩
  have hs : χ z + Q.axisTwist z = s :=
    smul_left_injective ℂ hn ((he v ha).symm.trans hv')
  refine ⟨c,sub_eq_zero.mp (h.detects _ ?_ ?_)⟩
  · rw [map_sub,he x hx,hs,map_smul,hv',smul_sub,smul_comm c s]
  rw [map_sub,map_smul,hc,sub_self]

end AngularCounit

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
