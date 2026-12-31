import SharedGK.Modules.Basic
import ClassicalFPP.LieRestrictionCharacter
import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.SectionSevenParity

/-! Determinant twists and evaluation in ordinary induction. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]

namespace Orientation

/-- A sign twist with zero differential, evaluated on complex points. -/
structure Signed (X : Representations.{0} P) (a : (A →ₐ[ℂ] ℂ) → ℂ)
    (T : End ℂ X.V) : Prop where
  square : ∀ v, T (T v) = v
  compact : ∀ k v, T (atPoint k X.coaction v) = a k • atPoint k X.coaction (T v)
  lie : ∀ z v, T (X.action z v) = X.action z (T v)

variable (j : m →ₗ⁅ℂ⁆ g) (r : A →ₐc[ℂ] B)
    (X : Representations.{0} P) (Y : Representations.{0} M) (e : X.V →ₗ[ℂ] Y.V)

/-- The ordinary evaluation adjunction at one coefficient. -/
structure Reciprocal : Prop where
  intertwines : IntertwinesRestriction j r.toLinearMap X Y e
  universal : ∀ (V : Representations.{0} P) (f : V.V →ₗ[ℂ] Y.V),
    IntertwinesRestriction j r.toLinearMap V Y f →
      ∃! F : V.V →ₗ[ℂ] X.V, V.Intertwines X F ∧ e.comp F = f

variable {j r X Y e}

theorem Reciprocal.induce (R : Reciprocal j r X Y e) (χ : PairCharacter P)
    (hc : ∀ z, χ.differential z = 0) (hs : ∀ k : A →ₐ[ℂ] ℂ, k χ.value.val * k χ.value.val = 1)
    {T : End ℂ Y.V} (ht : Signed Y (fun q ↦ q (r χ.value.val)) T) :
    ∃ U : End ℂ X.V, Signed X (fun k ↦ k χ.value.val) U ∧ ∀ v, e (U v) = T (e v) := by
  let X' := pairCharacterTwist χ X
  have hm := (intertwinesRestriction_iff_inducingPoints hM.separates r j e).mp R.intertwines
  have h : IntertwinesRestriction j r.toLinearMap X' Y (T.comp e) := by
    refine (intertwinesRestriction_iff_inducingPoints hM.separates r j _).mpr ⟨?_,?_⟩
    · intro x v
      change T (e ((pairCharacterTwist χ X).action (j x) v)) = _
      rw [pairCharacterTwist_action,hc,zero_smul,add_zero,hm.1,ht.lie]
      rfl
    intro q v
    let k := q.comp r.toAlgHom
    have eq : atPoint k X'.coaction v = q (r χ.value.val) • atPoint k X.coaction v :=
      pairCharacterTwist_atPoint χ X k v
    change atPoint q Y.coaction (T (e v)) = T (e (atPoint k X'.coaction v))
    rw [eq,map_smul,← show atPoint q Y.coaction (e v) = e (atPoint k X.coaction v)
      from hm.2 q v,map_smul,ht.compact,smul_smul]
    change _ = (k χ.value.val * k χ.value.val) • _
    rw [hs,one_smul]
  obtain ⟨U₀,⟨hU,ev⟩,_⟩ := R.universal X' _ h
  let U : End ℂ X.V := U₀
  have he (v : X.V) : e (U v) = T (e v) := LinearMap.congr_fun ev v
  have hd (z : g) (v : X.V) : U (X.action z v) = X.action z (U v) := by
    have eq := hU.1 z v
    unfold X' at eq
    rw [pairCharacterTwist_action,hc,zero_smul,add_zero] at eq
    exact eq
  have hk (k : A →ₐ[ℂ] ℂ) (v : X.V) :
      U (atPoint k X.coaction v) = k χ.value.val • atPoint k X.coaction (U v) := by
    have hv := atPoint_natural k (c := X'.coaction) (d := X.coaction) U₀ hU.2.symm v
    rw [show atPoint k X'.coaction v = k χ.value.val • atPoint k X.coaction v from
      pairCharacterTwist_atPoint χ X k v,map_smul] at hv
    change atPoint k X.coaction (U v) = k χ.value.val • U (atPoint k X.coaction v) at hv
    rw [hv,smul_smul,hs,one_smul]
  refine ⟨U,⟨?_,hk,hd⟩,he⟩
  have h₂ : X.Intertwines X (U.comp U) := by
    refine ⟨fun z v ↦ ?_,?_⟩
    · change U (U (X.action z v)) = X.action z (U (U v))
      rw [hd,hd]
    symm
    refine colinear_of_algebraicPoints hP.separates (c := X.coaction) (d := X.coaction) _ ?_
    intro k v
    change U (U (atPoint k X.coaction v)) = atPoint k X.coaction (U (U v))
    rw [hk,map_smul,hk,smul_smul,hs,one_smul]
  have h₀ : X.Intertwines X (LinearMap.id : End ℂ X.V) := ⟨fun _ _ ↦ rfl,by simp⟩
  have hh : U.comp U = (LinearMap.id : End ℂ X.V) :=
    (R.universal X e R.intertwines).unique
      ⟨h₂,LinearMap.ext fun v ↦ (he (U v)).trans ((congrArg T (he v)).trans (ht.square _))⟩
      ⟨h₀,LinearMap.comp_id _⟩
  exact LinearMap.congr_fun hh

#print axioms Reciprocal.induce
end Orientation
end ClassicalFPP.SectionSeven
