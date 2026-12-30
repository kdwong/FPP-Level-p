import AlgebraicFPP.CoverDescendingAction

/-! Compatibility, simplicity and finite compact multiplicities on the quotient. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour CompactFactor TauCeti.Comodule

namespace AlgebraicCover
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (F : AlgebraicCover P Q)
  (Y : Representations.{0} Q)

/-- Descent of the coaction along the compact quotient is compatible
with the Lie action transported by the inverse differential. -/
theorem descended_compatible
    (hs : Function.Surjective (coordinateTangentMap F.coordinates))
    (d : TauCeti.Comodule ℂ A Y.V)
    (hd : corestrictRationalComodule F.coordinates.toCoalgHom d = Y.coaction) :
    P.Compatible d (Y.action.comp F.lie.symm.toLieHom) := by
  apply (P.compatible_iff _ _).mpr
  constructor
  · intro X
    obtain ⟨Z,rfl⟩ := hs X
    apply LinearMap.ext
    intro v
    change Y.action (F.lie.symm (P.inclusion (coordinateTangentMap F.coordinates Z))) v =
      LinearMap.tensorComponent (tangentFunctional A (coordinateTangentMap F.coordinates Z))
        (d.coact v)
    rw [← F.inclusion,F.lie.symm_apply_apply,coordinateTangentMap_functional]
    have he := LinearMap.congr_fun (Y.differential Z) v
    change Y.action (Q.inclusion Z) v = LinearMap.tensorComponent (tangentFunctional B Z)
      (Y.coaction.coact v) at he
    rw [← hd] at he
    exact he.trans (corestrict_coactComponent F.coordinates.toCoalgHom d
      (tangentFunctional B Z) v)
  letI := P.adjoint
  letI := d
  letI := tensor ℂ A g Y.V
  let T := TensorProduct.lift (Y.action.comp F.lie.symm.toLieHom).toLinearMap
  refine ⟨⟨T,?_⟩,rfl⟩
  apply (corestrict_colinear_iff F.coordinates.toCoalgHom F.injective
    (tensor ℂ A g Y.V) d T).mp
  rw [corestrict_tensor_eq F.coordinates P.adjoint d,hd]
  letI := corestrictRationalComodule F.coordinates.toCoalgHom P.adjoint
  letI := Y.coaction
  letI := tensor ℂ B g Y.V
  exact (F.descendingAction Y).map_coact

theorem descended_simple (d : TauCeti.Comodule ℂ A Y.V)
    (hd : corestrictRationalComodule F.coordinates.toCoalgHom d = Y.coaction)
    (hi : Y.IsIrreducible) :
    JointlySimple d (Y.action.comp F.lie.symm.toLieHom) := by
  unfold Representations.IsIrreducible at hi
  rw [← hd] at hi
  letI := d
  letI := corestrictRationalComodule F.coordinates.toCoalgHom d
  let E := corestrictSubcomoduleOrderIso F.coordinates.toCoalgHom F.injective d
  refine ⟨hi.1,?_⟩
  intro S hS
  have ht : ∀ x v, v ∈ E S → Y.action x v ∈ E S := by
    intro x v hv
    have h : Y.action (F.lie.symm (F.lie x)) v ∈ S := hS (F.lie x) v hv
    rw [F.lie.symm_apply_apply] at h
    exact h
  rcases hi.2 (E S) ht with hb | ht
  · exact Or.inl (E.injective (hb.trans E.map_bot.symm))
  exact Or.inr (E.injective (ht.trans E.map_top.symm))

theorem descended_admissible (d : TauCeti.Comodule ℂ A Y.V)
    (hd : corestrictRationalComodule F.coordinates.toCoalgHom d = Y.coaction)
    (hh : Y.IsHarishChandra) : FiniteTypeMultiplicities d := by
  letI := d
  intro n c _
  letI := c
  letI := corestrictRationalComodule F.coordinates.toCoalgHom c
  letI := corestrictRationalComodule F.coordinates.toCoalgHom d
  have h := Y.finite_compactHom hh _ (corestrictRationalComodule F.coordinates.toCoalgHom c)
  rw [← hd] at h
  letI : Module.Finite ℂ (Hom ℂ B (Fin n → ℂ) Y.V) := h
  exact Module.Finite.equiv
    (corestrictHomEquiv_of_injective F.coordinates.toCoalgHom F.injective c d).symm

end AlgebraicCover

end ClassicalFPP
