import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.LieTensorProjection

/-! Restriction of a standard module to a simple ideal. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

/-- A module and a specified map into its Lie algebra. -/
structure RestrictedModule (g : Type) where
  A : Type
  [ring : CommRing A]
  [hopf : HopfAlgebra ℂ A]
  l : Type
  [lie : LieRing l]
  [alg : LieAlgebra ℂ l]
  P : GKCoordinates A l
  [pres : P.Presentation]
  Z : Representations.{0} P
  j : g → l

namespace RestrictedModule
attribute [instance] ring hopf lie alg pres

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

def along {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation] (Z : Representations.{0} L) (j : g → l) :
    RestrictedModule g := { A := B, l := l, P := L, Z := Z, j := j }

variable (U : RestrictedModule g) (J S : Representations.{0} P)

/-- The restriction is isotypic with the specified first action. -/
def IsMultiple : Prop :=
  Nontrivial U.Z.V ∧
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (T : J.V ⊗[ℂ] W →ₗ[ℂ] U.Z.V), Function.Bijective T ∧
    ∀ x v w, T (J.action x v ⊗ₜ[ℂ] w) = U.Z.action (U.j x) (T (v ⊗ₜ[ℂ] w))

/-- Occurrence in an ambient standard module whose restriction to the
first Lie algebra embeds in a tensor product with first factor S. -/
def OccursInStandard : Prop :=
  ∃ (N : Representations.{0} U.P), U.Z.IsSubquotient N ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (T : N.V →ₗ[ℂ] S.V ⊗[ℂ] W), Function.Injective T ∧
      ∀ x v, T (N.action (U.j x) v) = (S.action x).rTensor W (T v)

theorem subquotient [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hc : ∀ x : A, x*x=x → x=0 ∨ x=1)
    (hJ : J.IsIrreducible) (hm : U.IsMultiple J) (hs : U.OccursInStandard S) :
    J.IsSubquotient S := by
  obtain ⟨hn,W,_,_,T,ht,ha⟩ := hm
  obtain ⟨N,hN,W',_,_,E,he,hL⟩ := hs
  exact U.Z.tensor_first_subquotient J U.j T ht ha R.separates hc hJ hn N S hN E he hL

theorem self (hJ : Nontrivial J.V) : (along J id).IsMultiple J := by
  refine ⟨hJ,ℂ,inferInstance,inferInstance,(TensorProduct.rid ℂ J.V).toLinearMap,
    (TensorProduct.rid ℂ J.V).bijective,?_⟩
  intro x v t
  change TensorProduct.rid ℂ J.V (J.action x v ⊗ₜ[ℂ] t) =
    J.action x (TensorProduct.rid ℂ J.V (v ⊗ₜ[ℂ] t))
  rw [TensorProduct.rid_tmul,TensorProduct.rid_tmul,map_smul]

#print axioms subquotient
#print axioms self
end RestrictedModule
end ClassicalFPP.SectionSeven
