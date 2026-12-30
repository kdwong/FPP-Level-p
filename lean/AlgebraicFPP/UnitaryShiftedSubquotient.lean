import AlgebraicFPP.UnitarySelectedAngular
import AlgebraicFPP.ActionSubquotient
import ClassicalFPP.ConnectedLieSubspaces

/-! The angular subquotient on a connected covering of the Levi. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

variable {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [W : M.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]

/-- The prescribed compact line determines the translated constituent
of the principal series on a connected covering group. -/
def ShiftedPrincipalSubquotient (e : l ≃ₗ⁅ℂ⁆ Q.levi) (a : l → ℂ)
    (X : Representations.{0} M) : Prop :=
  ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z ∧
    IsActionSubquotient (fun x ↦ X.action x)
      (fun x ↦ Z.action (e x) + a x • LinearMap.id)

/-- The angular constituent is identified by the labelled
infinitesimal character and its compact type. -/
theorem shifted_principal_subquotient
    (hd : d.IsValid) (u : ℝ) (e : l ≃ₗ⁅ℂ⁆ Q.levi) (X : Representations.{0} M)
    (hc : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1) (hi : X.IsIrreducible)
    (ha : Q.HasAngularLine u (X.action.comp e.symm.toLieHom))
    (hχ : Q.HasBlockCharacter u (X.action.comp e.symm.toLieHom)) :
    Q.ShiftedPrincipalSubquotient e (fun x ↦ -(u : ℂ) * (C.lie (e x).val).trace) X := by
  let ρ := X.action.comp e.symm.toLieHom
  have hs (N : Submodule ℂ X.V) (hn : ∀ x v, v ∈ N → ρ x v ∈ N) : N = ⊥ ∨ N = ⊤ := by
    letI : LieRingModule l X.V := LieRingModule.compLieHom X.V X.action
    letI : LieModule ℂ l X.V := LieModule.compLieHom X.V X.action
    letI : LieModule.IsIrreducible ℂ l X.V :=
      X.lieIrreducible_of_connected W.separates hc hi
    let T : LieSubmodule ℂ l X.V := { N with
      lie_mem := by
        intro x v hv
        have ht := hn (e x) v hv
        change X.action (e.symm (e x)) v ∈ N at ht
        rw [e.symm_apply_apply] at ht
        exact ht }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with ht | ht
    · exact .inl (congrArg LieSubmodule.toSubmodule ht)
    exact .inr (congrArg LieSubmodule.toSubmodule ht)
  obtain ⟨Z,hZ,_,J,_,⟨S,i,q',hi,hq⟩,hj⟩ := Q.exists_angular_subquotient hd
  obtain ⟨f,hf⟩ := (hj u).2.2 ρ hs ha hχ
  refine ⟨Z,hZ,S.V,inferInstance,inferInstance,GK.linear i,
    f.toLinearMap.comp (GK.linear q'),GK.injective i,f.surjective.comp (GK.surjective q'),?_⟩
  intro x v
  let a := -(u : ℂ) * (C.lie (e x).val).trace
  refine ⟨S.lieAction (e x) v + a • v,?_,?_⟩
  · rw [map_add,map_smul,GK.lie]
    rfl
  · change f (GK.linear q' _) = X.action x (f (GK.linear q' v))
    rw [map_add (GK.linear q'),map_smul (GK.linear q'),GK.lie]
    have he := hf (e x) (GK.linear q' v)
    change _ = X.action (e.symm (e x)) _ at he
    rw [e.symm_apply_apply] at he
    exact he

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
