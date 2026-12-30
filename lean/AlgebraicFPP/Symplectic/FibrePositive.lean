import AlgebraicFPP.Symplectic.FibreHeights
import AlgebraicFPP.Symplectic.PositiveFactorMap

/-! The positive roots in an ordered union of general linear factors. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

variable {A₁ B₁ : Type} {g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} (Q₁ : ProperThetaStableParabolic P₁ B₁)


namespace Fibre.Selection

variable {I J : Type} [Fintype I] [Fintype J] {w : I → ℝ} {u : J → ℝ}
    (a : Selection w u) (D : Realization Q.l w) (E : Realization Q₁.l u)

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "j₁" => LieSubalgebra.inclusion Q₁.cartan_le_levi
local notation "e" => a.product D E
local notation "S" => (a.project D E).ker
local notation "f" => (e).toLieHom.comp (LieHom.inl ℂ Q₁.l (S))
local notation "pr" => (LieHom.fst ℂ Q₁.l (S)).comp (e).symm.toLieHom
local notation "H" => (j) Q.C.positiveElement
local notation "K" => (j₁) Q₁.C.positiveElement

theorem positive_inclusion (r : Q.C.h →ₗ⁅ℂ⁆ Q₁.C.h)
    (hr : (j₁).comp r = (pr).comp (j))
    (hd : (D.matrix (H)).IsDiag) (hb : (E.matrix (K)).IsDiag)
    (ho : a.Ordered D E (H) (K))
    (x : Q₁.leviPositiveRootSubalgebra) :
    (e) (x.val,0) ∈ Q.leviPositiveRootSubalgebra := by
  have compat (Z : Q.C.h) (y : Q₁.l) : ⁅(j) Z,(f) y⁆ = (f) ⁅(j₁) (r Z),y⁆ := by
    apply (e).symm.injective
    change (e).symm ⁅(j) Z,(e) (y,0)⁆ = (e).symm ((e) (⁅(j₁) (r Z),y⁆,0))
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    have h₁ : ((e).symm ((j) Z)).1 = (j₁) (r Z) := (DFunLike.congr_fun hr Z).symm
    exact Prod.ext (congrArg (fun t ↦ ⁅t,y⁆) h₁) (lie_zero _)
  refine map_positive Q₁ Q (f) r compat ?_ x
  intro χ y hn hy
  have he : ⁅(H),(f) y⁆ = χ (r Q.C.positiveElement) • (f) y := by
    rw [compat,hy,map_smul]
  exact a.extends_positive D E ho hd hb y _ _ hn (hy _) he

theorem positive_projection (i : Q₁.C.h →ₗ⁅ℂ⁆ Q.C.h)
    (hi : (j).comp i = (f).comp (j₁))
    (hd : (D.matrix (H)).IsDiag) (hb : (E.matrix (K)).IsDiag)
    (ho : a.Ordered D E (H) (K))
    (x : Q.leviPositiveRootSubalgebra) :
    ((e).symm x.val).1 ∈ Q₁.leviPositiveRootSubalgebra := by
  have compat (Z : Q₁.C.h) (y : Q.l) : ⁅(j₁) Z,(pr) y⁆ = (pr) ⁅(j) (i Z),y⁆ := by
    have he : (j) (i Z) = (e) ((j₁) Z,0) := DFunLike.congr_fun hi Z
    change ⁅(j₁) Z,((e).symm y).1⁆ = ((e).symm ⁅(j) (i Z),y⁆).1
    rw [he,LieEquiv.map_lie,LieEquiv.symm_apply_apply] <;> rfl
  refine map_positive Q Q₁ (pr) i compat ?_ x
  intro χ y hn hy
  have he : ⁅(K),(pr) y⁆ = χ (i Q₁.C.positiveElement) • (pr) y := by
    rw [compat,hy,map_smul]
  exact a.projects_positive D E ho hd hb y _ _ hn (hy _) he

end Fibre.Selection
end ClassicalFPP.PolarRestriction
