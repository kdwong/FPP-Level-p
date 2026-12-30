import AlgebraicFPP.Symplectic.TensorSubquotient

/-! Projection to a tensor factor under restriction to a Lie subalgebra. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048
namespace ClassicalFPP.Representations
open RationalComodule

variable {B C g h W : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    [AddCommGroup W] [Module ℂ W]
    (Z : Representations.{0} P) (J : Representations.{0} Q) (j : h → g)
    (T : J.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Bijective T)
    (hLie : ∀ x v w, T (J.action x v ⊗ₜ[ℂ] w) = Z.action (j x) (T (v ⊗ₜ[ℂ] w)))

include hT hLie in
/-- Taking the coefficient of a vector in a basis of the second
tensor factor gives a nonzero intertwiner. -/
theorem tensor_first_map (hn : Nontrivial Z.V) :
    ∃ p : Z.V →ₗ[ℂ] J.V, (∃ v, p v ≠ 0) ∧
      ∀ x v, p (Z.action (j x) v) = J.action x (p v) := by
  have act (x : h) (v : J.V ⊗[ℂ] W) :
      T ((J.action x).rTensor W v) = Z.action (j x) (T v) := by
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero,map_zero]
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul v w => rw [LinearMap.rTensor_tmul,hLie]
  letI := hn
  let F := LinearEquiv.ofBijective T hT
  obtain ⟨v,hv⟩ := exists_ne (0 : Z.V)
  let b := Module.Free.chooseBasis ℂ W
  obtain ⟨i,hi⟩ : ∃ i, LinearMap.tensorComponent (b.coord i) (F.symm v) ≠ 0 := by
    by_contra h
    apply hv
    apply F.symm.injective
    rw [map_zero]
    refine tensor_eq_of_separating_functionals b.coord
      (fun _ _ he ↦ b.repr.injective (Finsupp.ext he)) ?_
    intro i
    rw [map_zero]
    exact Classical.byContradiction fun hi ↦ h ⟨i,hi⟩
  refine ⟨(LinearMap.tensorComponent (b.coord i)).comp F.symm.toLinearMap,⟨v,hi⟩,?_⟩
  intro x z
  obtain ⟨u,rfl⟩ := F.surjective z
  have he : Z.action (j x) (F u) = F ((J.action x).rTensor W u) :=
    (act x u).symm
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,he,F.symm_apply_apply]
  exact tensor_coordinate_action _ _ _

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C)]

include hT hLie in
/-- An irreducible first tensor factor of a subquotient descends
through an equivariant embedding into a multiple of the target module. -/
theorem tensor_first_subquotient
    (hp : AlgebraicPointsSeparate C)
    (hc : ∀ x : C, x * x = x → x = 0 ∨ x = 1)
    (hJ : J.IsIrreducible) (hn : Nontrivial Z.V)
    (N : Representations.{0} P) (M : Representations.{0} Q)
    (hs : IsSubquotient Z N)
    {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂]
    (E : N.V →ₗ[ℂ] M.V ⊗[ℂ] V₂) (hE : Function.Injective E)
    (hL : ∀ x u, E (N.action (j x) u) = (M.action x).rTensor V₂ (E u)) :
    IsSubquotient J M := by
  obtain ⟨U,i,q,hi,hq⟩ := hs
  obtain ⟨p,⟨z,hz⟩,hp'⟩ := Z.tensor_first_map J j T hT hLie hn
  obtain ⟨v,rfl⟩ := hq z
  refine M.subquotient_of_tensor_embedding J hp hc hJ
    (fun x ↦ U.action (j x)) (E.comp (linearMap i)) (hE.comp hi)
    ?_ (p.comp (linearMap q)) ?_ ⟨v,hz⟩
  · intro x u
    exact (congrArg E ((morphism_intertwines i).1 (j x) u)).trans (hL x (linearMap i u))
  intro x u
  exact (congrArg p ((morphism_intertwines q).1 (j x) u)).trans (hp' x (linearMap q u))


end ClassicalFPP.Representations
