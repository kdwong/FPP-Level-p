import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSublistCoordinates

/-! Restriction of a tensor inclusion after separating unused factors. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open OrdinaryGrading.PairedLines Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

variable {n : ℕ} (b : Fin n ↪ Fin r)
  {B' l' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l'] [LieAlgebra ℂ l']
  {P' : GKCoordinates B' l'} [ρ' : P'.Presentation] {Y : Representations.{0} P'}
  {p' : Fin n → l' →ₗ⁅ℂ⁆ planeLie}
  {c' : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B'}
  {χ' : GroupLike ℂ B'} (U : DiscretePlaneTensorRealization Y (k ∘ b) p' c' χ')

variable {A m : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates A m} [ρ₀ : M.Presentation] (X : Representations.{0} M)
    (R : ProductCoordinates p c)
    {J : Type}
    (incl : m →ₗ[ℂ] Matrix J J ℂ)
    (gl : Matrix (Fin r × Bool) (Fin r × Bool) ℂ →ₗ[ℂ] Matrix J J ℂ)
    (lift : WithConv (A →ₐ[ℂ] ℂ) → Matrix (Fin r × Bool) (Fin r × Bool) ℂ → Prop)
    {G : Type} [Group G] (δ : Representation ℂ G W)
    (f : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)

    (D : TensorInclusion X R incl gl lift δ f)
    (R' : ProductCoordinates p' c') (hR : StandardProduct R χ) (hR' : StandardProduct R' χ')
local notation "rest" => ExteriorSpace b ⊗[ℂ] W
local notation "Gp" C:arg => WithConv (C →ₐ[ℂ] ℂ)

def sublistMap : X.V →ₗ[ℂ] Y.V ⊗[ℂ] (rest) :=
  ((TensorProduct.assoc ℂ Y.V (ExteriorSpace b) W).toLinearMap.comp
    ((cutTensor T b U).rTensor W)).comp f

include D in
theorem sublistMap_injective : Function.Injective (sublistMap T b U X f) :=
  (TensorProduct.assoc ℂ Y.V (ExteriorSpace b) W).injective.comp
    ((Module.Flat.rTensor_preserves_injective_linearMap _ (cutTensor_injective T b U)).comp D.inj)

theorem sublistMap_eq (a : End ℂ X.V) (a' : End ℂ Z.V) (a'' : End ℂ Y.V)
    (ha : ∀ x, f (a x) = a'.rTensor W (f x))
    (ha' : ∀ z, cutTensor T b U (a' z) = a''.rTensor (ExteriorSpace b) (cutTensor T b U z))
    (x : X.V) : sublistMap T b U X f (a x) = a''.rTensor (rest) (sublistMap T b U X f x) := by
  let e := (TensorProduct.assoc ℂ Y.V (ExteriorSpace b) W).toLinearMap
  have eq : e.comp ((a''.rTensor (ExteriorSpace b)).rTensor W) =
      (a''.rTensor (rest)).comp e := by
    apply TensorProduct.ext'
    intro z w
    rw [LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearMap.comp_apply]
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,TensorProduct.zero_tmul,map_zero,map_zero]
    | tmul y u => simp [e]
    | add z z' i j => simp only [map_add, TensorProduct.add_tmul,i,j]
  have eq' : (cutTensor T b U).rTensor W ∘ₗ a'.rTensor W =
      (a''.rTensor (ExteriorSpace b)).rTensor W ∘ₗ (cutTensor T b U).rTensor W := by
    apply TensorProduct.ext'
    intro z w
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,ha']
  unfold sublistMap
  rw [LinearMap.comp_apply,ha,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    ← LinearMap.comp_apply ((cutTensor T b U).rTensor W) (a'.rTensor W),eq',LinearMap.comp_apply]
  exact LinearMap.congr_fun eq _

include D hR' in
theorem sublistMap_lie (v : m) (t : l') (he : incl v = gl (expandBlock b (R'.lieMap t)))
    (x : X.V) : sublistMap T b U X f (X.action v x) =
      (Y.action t).rTensor (rest) (sublistMap T b U X f x) := by
  obtain ⟨u,hu⟩ := R.lieRange _ (expand_plane b _ (hR'.block t))
  exact sublistMap_eq T b U X f _ _ _ (D.lie v u (by rw [hu,he]))
    (cut_expansion T b U R R' u t hu) x

include D hR hR' in
theorem sublistMap_point (hk : ∀ i, 0 < k i) (v : Gp A) (q : Gp B')
    (he : lift v (extendBlock b (R'.pointMap q)))
    (x : X.V) : sublistMap T b U X f (atPoint v.ofConv X.coaction x) =
      (atPoint q.ofConv Y.coaction).rTensor (rest) (sublistMap T b U X f x) := by
  obtain ⟨u,hu⟩ := R.pointRange _ (extend_plane b _ (hR'.compact q)) (extend_orthogonal b (hR'.orth q))
  exact sublistMap_eq T b U X f _ _ _ (D.point v u (by rw [hu];exact he))
    (cut_extension T b U R R' hR hR' hk u q hu) x

#print axioms sublistMap_point
#print axioms sublistMap_lie
#print axioms sublistMap_injective
end PlaneTensor
end ClassicalFPP.SectionSeven
