import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCommonLevi
import ClassicalFPP.OrdinarySplitCharacterFromInvariantProjection
import ClassicalFPP.CartanCompactKillingForm

/-! Continuous parameters from the Killing form on commuting split axes. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u


namespace IsFlag
variable {H : ℂ ⊗[ℝ] g} {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {L : GKCoordinates B W} [pL : L.Presentation] {F : NormalizedData P.pairCoordinates L}
    (D : IsFlag P u H F)
local notation "κ" => killingForm ℂ (G)
local notation "q" => F.parabolicData.parabolic
local notation "π" => F.parabolicData.projection

omit [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem orthogonal_positive {Y X : ℂ ⊗[ℝ] g} (hy : ⁅H,Y⁆ = 0)
    (hx : X ∈ positiveAdjointSpace H) : κ Y X = 0 := by
  change X ∈ ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ (G) H).eigenspace z at hx
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | mem z x hx =>
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | mem hz x hx =>
      have he : ⁅H,x⁆ = z • x := Module.End.mem_eigenspace_iff.mp hx
      have hb : κ ⁅Y,H⁆ x = κ Y ⁅H,x⁆ :=
        LieModule.traceForm_apply_lie_apply ℂ (G) (G) Y H x
      rw [← lie_skew,hy,neg_zero,map_zero,LinearMap.zero_apply,he,map_smul,smul_eq_mul] at hb
      exact (mul_eq_zero.mp hb.symm).resolve_left (fun e ↦ ne_of_gt hz (by rw [e,Complex.zero_re]))

include D

theorem zeroBrackets (Y : G) (hY : ∀ Z ∈ W, ⁅Y,Z⁆ = 0) (x y : q) :
    κ Y (⁅x,y⁆ : q).val = 0 := by
  have hh : ⁅H,Y⁆ = 0 := by
    rw [← lie_skew]
    exact (congrArg Neg.neg (hY H (by rw [D.centralizer]; exact lie_self H))).trans neg_zero
  have hx := orthogonal_positive hh (D.difference ⁅x,y⁆)
  rw [map_sub,sub_eq_zero,LieHom.map_lie] at hx
  rw [hx]
  change κ Y ⁅(π x).val,(π y).val⁆ = 0
  exact (LieModule.traceForm_apply_lie_apply ℂ (G) (G) Y (π x).val (π y).val).symm.trans
    (by rw [hY _ (π x).property,map_zero,LinearMap.zero_apply])

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem fixedAt (Y : G) (hY : (O).adjoint.coact Y = Y ⊗ₜ[ℂ] (1:B))
    (p : B →ₐ[ℂ] ℂ) (x : q) :
    κ Y (atPoint p F.parabolicData.parabolicPair.adjoint x).val = κ Y x.val := by
  let A' := F.parabolicData.ambientPair
  let e := atPointLieEquiv p A'.adjoint F.parabolicData.ambient_bracket
  have he : e Y = Y := by
    rw [atPointLieEquiv_apply]
    change LinearMap.tensorComponent p.toLinearMap (A'.adjoint.coact Y) = Y
    have ha : A'.adjoint.coact Y = (O).adjoint.coact Y := by
      change F.parabolicData.ambientPair.adjoint.coact Y = _
      rw [F.parabolicData.compact.adjoint_eq,D.compact]
      rfl
    rw [ha,hY,LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  have hx : e x.val = (atPoint p F.parabolicData.parabolicPair.adjoint x).val :=
    (atPointLieEquiv_apply _ _ _ _).trans
      (atPoint_natural p (q).incl.toLinearMap F.parabolicData.parabolic_adjoint x)
  exact (congrArg₂ (κ · ·) he.symm hx.symm).trans (killingForm_of_equiv_apply e _ _)

theorem compact_orthogonal (Y : G) (hY : Y ∈ P.p)
    (z : AlgebraicGroupLieAlgebra ℂ B) :
    κ Y (F.parabolicData.parabolicPair.inclusion z).val = 0 := by
  have hz : (F.parabolicData.parabolicPair.inclusion z).val ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    refine ⟨F.parabolicData.compact.tangent z,?_⟩
    exact (DFunLike.congr_fun F.parabolicData.compact.inclusion_eq z).symm.trans
      (DFunLike.congr_fun F.parabolicData.parabolic_inclusion z).symm
  exact (LieModule.traceForm_comm ℂ (G) (G) Y _).trans (P.compact_noncompact_killingForm ⟨_,hz⟩ ⟨Y,hY⟩)

#print axioms zeroBrackets
#print axioms fixedAt
end IsFlag
end ClassicalFPP.OrdinaryGrading
