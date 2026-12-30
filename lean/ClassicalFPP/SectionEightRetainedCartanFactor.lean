import ClassicalFPP.SectionEightRetainedAxes
import AlgebraicFPP.CartanFactorRoots

/-! Cartan restriction and extension along the product covering of the selected Levi. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d) (U : BottomLayerCartan D Q)
  {z : Fin d → ℝ} (T : DiagonalChamber C₁ z)

local notation "H₁" => L.compactRestriction C C₁
local notation "A₀" i:arg => C.coords.symm (Pi.single (L.index i) 1)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

local notation "inc₀" => L.axisInclusion C C₁ U T
local notation "pr₀" => L.axisProjection C C₁ U T

variable {S : Type} [LieRing S] [LieAlgebra ℂ S]
  (e : ((ℂ ⊗[ℝ] g₁) × S) ≃ₗ⁅ℂ⁆ Q.l)
  (hc : ∀ H, (e.symm (Q.leviPair.inclusion (U.tangent H))).1 =
    (L.compactRestriction C C₁ H).val.val)
  (hz : ∀ i, (e.symm (Q.leviPair.inclusion
    (U.tangent (C.coords.symm (Pi.single (L.index i) 1))))).2 = 0)

theorem coordinate_sum (Y : T.cartan.h) :
    ∑ i, T.basis i Y • T.coordinateElement i = Y := by
  apply T.embed.symm.injective
  apply C₁.coords.injective
  funext k
  change C₁.coords (T.embed.symm _) k = C₁.coords (T.embed.symm Y) k
  rw [← C₁.basis_apply,← C₁.basis_apply,← T.basis_apply,← T.basis_apply]
  simp [map_sum,T.basis_coordinate,smul_eq_mul,mul_ite]

theorem tangent_include (H : D.h) :
    (j) (U.includeCompact H) = Q.leviPair.inclusion (U.tangent H) := by
  apply Subtype.ext
  exact (U.include_eq H).trans (U.tangent_eq H).symm

include hc hz in
theorem included_axis (i : Fin d) :
    (j) (U.includeCompact (A₀ i)) = e ((T.coordinateElement i).val,0) := by
  apply e.symm.injective
  change e.symm ((j) (U.includeCompact (A₀ i))) = e.symm (e ((T.coordinateElement i).val,0))
  rw [tangent_include U,e.symm_apply_apply]
  refine Prod.ext ?_ (hz i)
  rw [hc,L.compactRestriction_axis]
  rfl

/-- The identification of the compact Cartans determines an identification
of the full Cartans, since these groups have equal rank. -/
def cartanFactor (hc : ∀ H, (e.symm (Q.leviPair.inclusion (U.tangent H))).1 =
    ((H₁) H).val.val)
    (hz : ∀ i, (e.symm (Q.leviPair.inclusion (U.tangent (A₀ i)))).2 = 0) :
    CartanFactor Q T.ordinaryCartan e where
  inclusion := inc₀
  projection := pr₀
  include_eq Y := by
    change (j) ((inc₀) Y) = e (Y.val,0)
    rw [L.axisInclusion_apply]
    let f := (e.toLieHom.comp (LieHom.inl ℂ (ℂ ⊗[ℝ] g₁) S)).comp T.cartan.h.incl
    have hf (i : Fin d) : (j) (U.includeCompact (A₀ i)) = f (T.coordinateElement i) :=
      L.included_axis C C₁ U T e hc hz i
    change _ = f Y
    have hy := congrArg f (coordinate_sum C₁ T Y)
    simp only [map_sum,map_smul,hf] at hy ⊢
    exact hy
  project_eq H := by
    obtain ⟨Y,rfl⟩ := (show Function.Surjective U.includeCompact from
      fun H ↦ ⟨U.projectCompact H,C.include_project U H⟩) H
    change ((pr₀) (U.includeCompact Y)).val = (e.symm ((j) (U.includeCompact Y))).1
    rw [L.axisProjection_apply,tangent_include U,hc]
    rfl

end ClassicalFPP.SectionEight.Retains
