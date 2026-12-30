import ClassicalFPP.SectionEightRetainedBlock
import ClassicalFPP.SectionEightCentralDirection

/-! Compact Cartan projection onto the retained factor and its dual. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t ε : ℤ}

local notation "S" => Sites.ofWeight m hm hp
local notation "S₀" => scalarSites d t
variable {A g A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d)

namespace Retains

/-- Projection to the compact Cartan on the retained indices. -/
def compactRestriction (L : Retains (S) d t) (H : D.h) : D₁.h :=
  C₁.coords.symm fun i ↦ C.coords H (L.index i)

theorem extendWeight_apply (L : Retains (S) d t)
    (ξ : Module.Dual ℂ D₁.h) (H : D.h) :
    L.extendWeight C C₁ ξ H = ξ (L.compactRestriction C C₁ H) := by
  let a : Module.Dual ℂ D.h →ₗ[ℂ] ℂ := LinearMap.applyₗ H
  let b : Module.Dual ℂ D₁.h →ₗ[ℂ] ℂ := LinearMap.applyₗ (L.compactRestriction C C₁ H)
  have he : a.comp (L.extendWeight C C₁) = b := by
    apply C₁.basis.ext
    intro i
    change L.extendWeight C C₁ (C₁.basis i) H = C₁.basis i (L.compactRestriction C C₁ H)
    rw [L.extendWeight_basis,C.basis_apply,C₁.basis_apply,compactRestriction,
      C₁.coords.apply_symm_apply]
  exact LinearMap.congr_fun he ξ

theorem compactRestriction_axis (L : Retains (S) d t) (i : Fin d) :
    L.compactRestriction C C₁ (C.coords.symm (Pi.single (L.index i) 1)) =
      C₁.coords.symm (Pi.single i 1) := by
  unfold compactRestriction
  rw [C.coords.apply_symm_apply]
  apply congrArg C₁.coords.symm
  funext j
  simp only [Pi.single_apply,L.injective.eq_iff]

theorem extendWeight_coordinate (L : Retains (S) d t) (ξ : Module.Dual ℂ D₁.h) (i : Fin d) :
    C.basis.repr (L.extendWeight C C₁ ξ) (L.index i) = C₁.basis.repr ξ i := by
  simp only [StarCoordinates.basis, Module.Basis.dualBasis_repr, Module.Basis.coe_ofEquivFun,
    L.extendWeight_apply, L.compactRestriction_axis]

/-- A highest weight supported on the complementary factor cannot
alter the determinant exponent on any retained axis. -/
theorem determinant_weight (L : Retains (S) d t)
    {η ζ : Module.Dual ℂ D.h} {ξ : Module.Dual ℂ D₁.h}
    (he : η = L.extendWeight C C₁ ξ + ζ)
    (hη : ∀ i, C.basis.repr η (L.index i) = (t:ℂ)/2)
    (hz : ∀ i, ζ (C.coords.symm (Pi.single (L.index i) 1)) = 0) :
    ξ = C₁.weight (fun _ ↦ t) := by
  apply C₁.basis.repr.injective
  ext i
  have h := hη i
  have hz₀ : C.basis.repr ζ (L.index i) = 0 := by
    simp only [StarCoordinates.basis, Module.Basis.dualBasis_repr, Module.Basis.coe_ofEquivFun, hz]
  rw [he,map_add,Finsupp.add_apply,L.extendWeight_coordinate,hz₀,add_zero] at h
  rw [h,StarCoordinates.weight,SectionSix.realCoordinateWeightMap_coefficients]
  push_cast
  <;> rfl

end Retains
end ClassicalFPP.SectionEight
