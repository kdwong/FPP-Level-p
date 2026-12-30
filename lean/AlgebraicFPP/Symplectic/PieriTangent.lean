import AlgebraicFPP.Symplectic.PieriPoints
import Mathlib.LinearAlgebra.Contraction

/-! The two tangent summands are a defining module times a dual defining module. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix

variable {p q : ℕ}

private def rankMap (p q : ℕ) :
    (Module.Dual ℂ V[p] ⊗[ℂ] V[q]) ≃ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ :=
  (dualTensorHomEquiv ℂ V[p] V[q]).trans Matrix.toLin'.symm

private theorem rankMap_apply (f : Module.Dual ℂ V[p]) (x : V[q]) (v : V[p]) :
    Matrix.toLin' (rankMap p q (f ⊗ₜ[ℂ] x)) v = f v • x := by
  rw [rankMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem rankMap_action (g : G[p]) (h : G[q]) (f : Module.Dual ℂ V[p]) (x : V[q]) :
    h.val * rankMap p q (f ⊗ₜ[ℂ] x) * (g⁻¹).val =
      rankMap p q (act (dualDefining p) g f ⊗ₜ[ℂ] act (centralNativeCompactDefining q) h x) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, rankMap_apply, rankMap_apply,
    map_smul, act_dual, act_defining]
  rfl

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] (C : UnitaryCompactCoordinates A₀ p q)
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]

def ProductAction (c : RationalRepresentation A₀ Z)
    (d : RationalRepresentation A[p] U) (e : RationalRepresentation A[q] W)
    (L : (U ⊗[ℂ] W) ≃ₗ[ℂ] Z) : Prop :=
  ∀ (g : G[p]) (h : G[q]) (x : U) (y : W),
    atPoint (C.points.symm (g,h)).ofConv c (L (x ⊗ₜ[ℂ] y)) =
      L (act d g x ⊗ₜ[ℂ] act e h y)

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) 𝔤} [P.Presentation]
    {F : UnitarySignatureContext P p q} {K : UnitaryMatrixCoordinates F}

theorem plus_tangent (t : K.HasStandardTangentRepresentations) :
    ∃ E, ProductAction K.compact (F.tangent .plus) (centralNativeCompactDefining p)
      (dualDefining q) E := by
  obtain ⟨e,_,he,_⟩ := t
  refine ⟨((TensorProduct.comm ℂ _ _).trans (rankMap q p)).trans e.symm,?_⟩
  intro g h x f
  apply e.injective
  simp only [he, K.compact.points.apply_symm_apply, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul, LinearEquiv.apply_symm_apply]
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using rankMap_action h g f x

theorem minus_tangent (t : K.HasStandardTangentRepresentations) :
    ∃ E, ProductAction K.compact (F.tangent .minus) (dualDefining p)
      (centralNativeCompactDefining q) E := by
  obtain ⟨_,e,_,he⟩ := t
  refine ⟨(rankMap p q).trans e.symm,?_⟩
  intro g h f x
  apply e.injective
  simp only [he, K.compact.points.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using rankMap_action g h f x

end ClassicalFPP.UnitaryPieri
