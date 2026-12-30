import AlgebraicFPP.CoverLieEquivalence
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.Subquotients.Subobjects

/-! Subquotients of the differentiated action on a connected pair. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W I J : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The family $d$ of linear operators is induced on a subquotient
of the family $a$. The two maps describe the subspace and the quotient
map. The last condition simultaneously expresses stability and
equivariance. -/
def IsActionSubquotient (d : I → Module.End ℂ W) (a : I → Module.End ℂ V) : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T)
    (i : T →ₗ[ℂ] V) (q : T →ₗ[ℂ] W), Function.Injective i ∧ Function.Surjective q ∧
    ∀ x v, ∃ w, i w = a x (i v) ∧ q w = d x (q v)

namespace IsActionSubquotient

theorem of_surjection {d : I → Module.End ℂ W} {a : I → Module.End ℂ V}
    (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (he : ∀ x v, q (a x v) = d x (q v)) : IsActionSubquotient d a :=
  ⟨V,inferInstance,inferInstance,LinearMap.id,q,Function.injective_id,hq,
    fun x v ↦ ⟨a x v,rfl,he x v⟩⟩

/-- Simultaneous restriction and scalar translation of the actions. -/
theorem translate {d : I → Module.End ℂ W} {a : I → Module.End ℂ V}
    (h : IsActionSubquotient d a)
    {e : J → Module.End ℂ W} {b : J → Module.End ℂ V}
    (ht : ∀ y, ∃ x c, (∀ v, b y v = a x v + (c : ℂ) • v) ∧
      ∀ w, e y w = d x w + c • w) :
    IsActionSubquotient e b := by
  obtain ⟨T,_,_,i,q,hi,hq,h⟩ := h
  refine ⟨T,inferInstance,inferInstance,i,q,hi,hq,?_⟩
  intro y v
  obtain ⟨x,c,hb,he⟩ := ht y
  obtain ⟨w,hw,hw'⟩ := h x v
  exact ⟨w + c • v,by rw [map_add,map_smul,hw,hb],by rw [map_add,map_smul,hw',he]⟩

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X Y : Representations.{0} P}

theorem of_pair (h : Representations.IsSubquotient X Y) :
    IsActionSubquotient X.action Y.action := by
  obtain ⟨S,i,q,hi,hq⟩ := h
  exact ⟨S.V,inferInstance,inferInstance,linearMap i,linearMap q,hi,hq,
    fun x v ↦ ⟨S.action x v,(morphism_intertwines i).1 x v,(morphism_intertwines q).1 x v⟩⟩

/-- For a connected compact group a Lie subquotient of rational
representations is a subquotient for the pair. -/
theorem to_pair [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    (h : IsActionSubquotient X.action Y.action) :
    Representations.IsSubquotient X Y := by
  obtain ⟨T,_,_,i,q,hi,hq,h⟩ := h
  let W := LinearMap.range i
  have ht (x : g) (v : Y.V) (hv : v ∈ W) : Y.action x v ∈ W := by
    obtain ⟨u,rfl⟩ := hv
    obtain ⟨w,hw,_⟩ := h x u
    exact ⟨w,hw⟩
  letI := Y.coaction
  let C := lieStableSubcomoduleOfConnected R.separates hc W (fun D v hv ↦ by
    have he := LinearMap.congr_fun (Y.differential D) v
    exact he ▸ ht (P.inclusion D) v hv)
  let S : Y.StableSubmodule := ⟨C,ht⟩
  let e := LinearEquiv.ofInjective i hi
  let p : S.asGK.V →ₗ[ℂ] X.V := q.comp e.symm.toLinearMap
  have hp (x : g) (v : S.asGK.V) :
      p (S.asGK.action x v) = X.action x (p v) := by
    obtain ⟨u,rfl⟩ := e.surjective v
    obtain ⟨w,hw,hw'⟩ := h x u
    have he : S.asGK.action x (e u) = e w := Subtype.ext hw.symm
    rw [he]
    change q (e.symm (e w)) = X.action x (q (e.symm (e u)))
    rw [e.symm_apply_apply,e.symm_apply_apply,hw']
  exact ⟨S.asGK,ofMap S.inclusion S.inclusion_intertwines,
    ofMap p (intertwines_of_lie hc S.asGK X p hp),
    fun _ _ he ↦ Subtype.ext he,hq.comp e.symm.surjective⟩

end IsActionSubquotient

end ClassicalFPP
