import SharedGK.Modules.Basic
import AlgebraicFPP.CompactCentralPoint
import ClassicalFPP.PairKernels
import ClassicalFPP.PairTensor
import AlgebraicFPP.SphericalStabilizerPoints

/-! A central compact symmetry of an inducing module with a possibly disconnected compact group. -/
noncomputable section
open Module CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

theorem central_under_restriction {A B : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] (u : A →ₐc[ℂ] B) (hu : Function.Surjective u)
    {c : B →ₐ[ℂ] ℂ} (hc : ∀ q, toConv (c.comp u.toAlgHom) * q = q * toConv (c.comp u.toAlgHom)) :
    ∀ q, toConv c * q = q * toConv c := by
  have hi : Function.Injective (pointPullback (F := ℂ) u) := by
    intro t v h
    apply WithConv.ext
    ext x
    obtain ⟨y,rfl⟩ := hu x
    exact DFunLike.congr_fun (congrArg ofConv h) y
  intro q
  apply hi
  rw [map_mul,map_mul]
  exact hc _

namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {M : GKCoordinates B l} [R : M.Presentation] (E : Representations.{0} M)

theorem negative_of_central_eigenvector (hE : E.IsIrreducible) (c : B →ₐ[ℂ] ℂ)
    (hc : ∀ q, toConv c * q = q * toConv c)
    (ha : ∀ X, atPoint c M.adjoint X = X)
    (v : E.V) (hv : v ≠ 0) (he : atPoint c E.coaction v = -v) :
    ∀ w, atPoint c E.coaction w = -w := by
  let f : E ⟶ E := GK.ofLinear (X := E) (Y := E) (atPoint c E.coaction + LinearMap.id)
    (by
      intro k w
      have hk (x : E.V) : E.compactAction k x = atPoint (R.point k) E.coaction x :=
        (LinearMap.congr_fun (DFunLike.congr_fun E.action_coaction k) x).symm.trans
          (R.action_apply E.coaction k x)
      rw [hk,hk,LinearMap.add_apply,LinearMap.add_apply,map_add,LinearMap.id_apply,LinearMap.id_apply,
        ←atPoint_convMul E.coaction (toConv c) (toConv (R.point k)),hc,atPoint_convMul])
    (by
      intro X w
      change atPoint c E.coaction (E.action X w) + E.action X w =
        E.action X (atPoint c E.coaction w + w)
      rw [E.atPoint_action,ha,map_add])
  let _ := E.coaction
  let K := linearKernel f
  have hm : v ∈ K.carrier := show atPoint c E.coaction v + v = 0 by rw [he,neg_add_cancel]
  rcases hE.2 K.carrier K.stable with h|h
  · rw [h] at hm
    exact (hv hm).elim
  intro w
  have hw : w ∈ K.carrier := by rw [h]; exact TauCeti.Subcomodule.mem_top _
  exact eq_neg_of_add_eq_zero_left hw

#print axioms negative_of_central_eigenvector
end Representations
end ClassicalFPP
