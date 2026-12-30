import AlgebraicFPP.Symplectic.LieRewrite
import AlgebraicFPP.Symplectic.ClosedSubpairs

/-! Lie inclusions and compact restrictions are unchanged when the
corresponding diagrams commute before and after a change of coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionTen

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
open ABPTV

theorem RationalComodule.atPoint_transport {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ A V) (e : W ≃ₗ[ℂ] V)
    (k : A →ₐ[ℂ] ℂ) (x : W) :
    e (atPoint k (transport d e) x) = atPoint k d (e x) := by
  letI := d
  letI := transport d e
  exact (atPoint_natural k (c := transport d e) (d := d) e.toLinearMap
    (transportHom d e).map_coact x).symm

namespace UnitaryMatrixCoordinates
variable {P : GKCoordinates A g} [R : P.Presentation] {j : h ≃ₗ⁅ℂ⁆ g}

theorem change_subspace {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ A V) (e : W ≃ₗ[ℂ] V)
    (f : V →ₗ[ℂ] g) (s : W →ₗ[ℂ] h) (hs : ∀ x, j (s x) = f (e x))
    (hf : (TensorProduct.map f LinearMap.id).comp d.coact = P.adjoint.coact.comp f) :
    (TensorProduct.map s LinearMap.id).comp (transport d e).coact =
      (P.inLie j).adjoint.coact.comp s := by
  apply colinear_of_algebraicPoints (c := transport d e) (d := (P.inLie j).adjoint)
    R.separates s
  intro k x
  apply (show Function.Injective j from j.injective)
  have hp : j (atPoint k (P.inLie j).adjoint (s x)) = atPoint k P.adjoint (j (s x)) :=
    (P.inLie_identifies j).adjoint k (s x)
  rw [hs,hp,hs,atPoint_transport]
  exact (atPoint_natural k f hf (e x)).symm

theorem PairLieInclusion.change {l m : Type} [LieRing l] [LieAlgebra ℂ l]
    [LieRing m] [LieAlgebra ℂ m] {T : GKCoordinates A l} [T.Presentation]
    {f : l →ₗ⁅ℂ⁆ g} (hf : PairLieInclusion T P f)
    (e : m ≃ₗ⁅ℂ⁆ l) (s : m →ₗ⁅ℂ⁆ h) (hs : ∀ x, j (s x) = f (e x)) :
    PairLieInclusion (T.inLie e) (P.inLie j) s := by
  refine ⟨?_,change_subspace T.adjoint e.toLinearEquiv f.toLinearMap s.toLinearMap hs hf.2⟩
  apply LieHom.ext
  intro t
  apply (show Function.Injective j from j.injective)
  rw [LieHom.comp_apply,hs,(T.inLie_identifies e).tangent_fixed,
    (P.inLie_identifies j).tangent_fixed]
  exact DFunLike.congr_fun hf.1 t

theorem PairCompactRestriction.change {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    {Q : GKCoordinates D h} [Q.Presentation] {S : GKCoordinates B g} [U : S.Presentation]
    {a : A ≃ₐc[ℂ] D} {r : A →ₐc[ℂ] B}
    (hr : PairCompactRestriction P S r) (u : Identifies P Q a j)
    (s : D →ₐc[ℂ] B) (he : r = s.comp a.toBialgHom) :
    PairCompactRestriction Q (S.inLie j) s := by
  subst r
  refine ⟨⟨coordinateTangentMap s,coordinateTangentMap_functional s,?_⟩,?_⟩
  · apply LieHom.ext
    intro t
    apply (show Function.Injective j from j.injective)
    rw [LieHom.comp_apply,u.tangent,(S.inLie_identifies j).tangent_fixed]
    have hx := hr.inclusion t
    rw [coordinateTangentMap_comp,LieHom.comp_apply] at hx
    exact hx
  · change (S.inLie j).adjoint = (compactPullback Q s).adjoint
    apply TauCeti.Comodule.ext
    apply LinearMap.ext
    intro x
    apply tensor_eq_of_algebraicPoints U.separates
    intro k
    change atPoint k (S.inLie j).adjoint x = atPoint k (compactPullback Q s).adjoint x
    apply (show Function.Injective j from j.injective)
    have hp : j (atPoint k (S.inLie j).adjoint x) = atPoint k S.adjoint (j x) :=
      (S.inLie_identifies j).adjoint k x
    rw [hp]
    have he := compactPullback_point Q s (toConv k) x
    change atPoint k (compactPullback Q s).adjoint x =
      atPoint (k.comp s.toAlgHom) Q.adjoint x at he
    rw [he,u.adjoint]
    exact hr.point (toConv k) (j x)

end UnitaryMatrixCoordinates

end ClassicalFPP
