import AlgebraicFPP.Symplectic.SemilinearPairMap
import AlgebraicFPP.Symplectic.ConjugatePairs

/-! Tensoring with a character under conjugation. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}


namespace Representations.Antilinear

variable {U V U' V' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
    (a : U ≃ₛₗ[starRingEnd ℂ] U') (b : V ≃ₛₗ[starRingEnd ℂ] V') (f : U ≃ₗ[ℂ] V)

def equiv : U' ≃ₗ[ℂ] V' := (a.symm.trans f).trans b

theorem equiv_apply (x : U) : equiv a b f (a x) = b (f x) := by
  change b (f (a.symm (a x))) = _
  rw [a.symm_apply_apply]

theorem twisted_tensor (γ : CoordinateConjugation B) (d : B) (z : U ⊗[ℂ] B) :
    TensorProduct.congr b γ.equiv
      (TensorProduct.map f.toLinearMap ((LinearMap.mul ℂ B).flip d) z) =
    TensorProduct.map (equiv a b f).toLinearMap ((LinearMap.mul ℂ B).flip (γ.equiv d))
      (TensorProduct.congr a γ.equiv z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ h k => simp only [map_add,h,k]
  | tmul v w =>
    rw [TensorProduct.map_tmul,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
      TensorProduct.map_tmul]
    change b (f v) ⊗ₜ[ℂ] γ.equiv (w * d) =
      equiv a b f (a v) ⊗ₜ[ℂ] (γ.equiv w * γ.equiv d)
    rw [equiv_apply,γ.map_mul]

end Representations.Antilinear

namespace Representations.AntiIso
open Antilinear

variable {g' h' : Type*} [LieRing g'] [LieAlgebra ℂ g'] [LieRing h'] [LieAlgebra ℂ h']
    {P' : GKCoordinates B g'} {Q' : GKCoordinates B h'}
    [P.Presentation] [Q.Presentation] [P'.Presentation] [Q'.Presentation]
    {s : g ≃ₛₗ[starRingEnd ℂ] g'} {t : h ≃ₛₗ[starRingEnd ℂ] h'}
    {X : Representations.{u} P} {Y : Representations.{u} Q}
    {X' : Representations.{u} P'} {Y' : Representations.{u} Q'}
    (L : AntiIso γ.equiv s X X') (N : AntiIso γ.equiv t Y Y')
    (f : X.V ≃ₗ[ℂ] Y.V)

theorem coact_twist {d d' : B} (hd : d' = γ.equiv d)
    (h : Y.coact.comp f.toLinearMap =
      (TensorProduct.map f.toLinearMap ((LinearMap.mul ℂ B).flip d)).comp X.coact) :
    Y'.coact.comp (equiv L.e N.e f).toLinearMap =
      (TensorProduct.map (equiv L.e N.e f).toLinearMap
        ((LinearMap.mul ℂ B).flip d')).comp X'.coact := by
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := L.e.surjective v
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Antilinear.equiv_apply,N.compact,L.compact,hd]
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at hv
  rw [hv,twisted_tensor L.e N.e f γ d]

theorem action_twist {j : h →ₗ⁅ℂ⁆ g} {j' : h' →ₗ⁅ℂ⁆ g'}
    {r : h → ℂ} {r' : h' → ℂ} (hj : ∀ x, j' (t x) = s (j x))
    (hr : ∀ x, r' (t x) = conj (r x))
    (hf : ∀ x v, Y.action x (f v) = f (X.action (j x) v + r x • v))
    (x : h') (v : X'.V) :
    Y'.action x (equiv L.e N.e f v) =
      equiv L.e N.e f (X'.action (j' x) v + r' x • v) := by
  obtain ⟨x,rfl⟩ := t.surjective x
  obtain ⟨v,rfl⟩ := L.e.surjective v
  rw [Antilinear.equiv_apply,← N.lie,hf,hj,hr,← L.lie,← map_smulₛₗ L.e,← map_add L.e,Antilinear.equiv_apply]

end Representations.AntiIso
end ClassicalFPP
