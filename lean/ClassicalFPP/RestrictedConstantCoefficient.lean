import SharedGK.HeckeAlgebras.PairRestrictionData
import SharedGK.RationalRepresentations.SeparatingPoints

/-! A single constant matrix coefficient has vanishing derivative.
No invariance of the vector or of the functional is required. -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {A B V W I : Type*} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
open RationalComodule

/-- Suppose that a matrix coefficient is constant on a separating family
of points of a subgroup. Its derivative vanishes on the Lie algebra of
that subgroup. The coefficient may have values in a vector space. -/
theorem RationalComodule.differential_constant_restriction (p : I → B →ₐ[ℂ] ℂ)
    (hp : SeparatingPointFamily p) (φ : A →ₐ[ℂ] B)
    (c : TauCeti.Comodule ℂ A V) (f : V →ₗ[ℂ] W) (v : V)
    (hf : ∀ i, f (atPoint ((p i).comp φ) c v) = f v)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    f (LinearMap.tensorComponent ((tangentFunctional B D).comp φ.toLinearMap) (c.coact v)) = 0 := by
  have h : TensorProduct.map f φ.toLinearMap (c.coact v) = (f v) ⊗ₜ[ℂ] (1:B) := by
    apply tensor_eq_of_separatingPoints p hp
    intro i
    rw [LinearMap.tensorComponent_map,LinearMap.tensorComponent_tmul,
      AlgHom.toLinearMap_apply,map_one,one_smul]
    exact hf i
  have hz : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  rw [← LinearMap.tensorComponent_map,h,LinearMap.tensorComponent_tmul,hz,zero_smul]

namespace GKCoordinates.CompactRestriction
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} {Q : GKCoordinates B g}
  (r : GKCoordinates.CompactRestriction P Q)

/-- If a linear functional is constant on the orbit of $X$ under the
compact subgroup, it vanishes on every bracket $[Y,X]$ with $Y$ in
the Lie algebra of the subgroup. -/
theorem kills_bracket (hd : ∀ D X,
      LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact X) = ⁅P.inclusion D,X⁆)
    (p : I → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p) (f : g →ₗ[ℂ] W) (X : g)
    (hf : ∀ i, f (atPoint ((p i).comp r.coordinate.toAlgHom) P.adjoint X) = f X)
    {Y : g} (hY : Y ∈ Q.inclusion.range) : f ⁅Y,X⁆ = 0 := by
  obtain ⟨D,rfl⟩ := hY
  have h := differential_constant_restriction p hp r.coordinate.toAlgHom P.adjoint f X hf D
  change f (LinearMap.tensorComponent
    ((tangentFunctional B D).comp r.coordinate.toCoalgHom.toLinearMap) (P.adjoint.coact X)) = 0 at h
  rw [r.inclusion_eq]
  change f ⁅P.inclusion (r.tangent D),X⁆ = 0
  rwa [r.tangent_eq,hd] at h

end GKCoordinates.CompactRestriction
end ClassicalFPP
