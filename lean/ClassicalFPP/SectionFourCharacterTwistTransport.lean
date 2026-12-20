import ClassicalFPP.PairTwistIrreducibility
import ClassicalFPP.PolynomialCharacterTwist
import ClassicalFPP.ExternalBottomLayer

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

/-- An algebraic character of a pair, including its infinitesimal character. -/
structure PairCharacter (P : AlgebraicPair B g) where
  value : GroupLike ℂ B
  differential : g →ₗ⁅ℂ⁆ ℂ
  adjoint : ∀ x, differential.toLinearMap.rTensor B (P.adjoint.coact x) =
    differential x ⊗ₜ[ℂ] (1 : B)
  tangent : ∀ D, differential (P.inclusion D) = tangentFunctional B D (value : B)

private theorem characterShift_natural {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c : B) (f : U →ₗ[ℂ] V) :
    (RationalComodule.shift V c).comp (f.rTensor B) =
      (f.rTensor B).comp (RationalComodule.shift U c) := by
  apply TensorProduct.ext'
  intro v b
  rfl

private theorem characterShift_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : GroupLike ℂ B) : Function.Injective (RationalComodule.shift V (c : B)) := by
  have hcancel : (RationalComodule.shift V (antipode ℂ (c : B))).comp
      (RationalComodule.shift V (c : B)) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v b
    change v ⊗ₜ[ℂ] ((b * (c : B)) * antipode ℂ (c : B)) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, c.isGroupLikeElem_val.mul_antipode_cancel, mul_one]
  intro x y h
  have e := congrArg (RationalComodule.shift V (antipode ℂ (c : B))) h
  simpa only [← LinearMap.comp_apply, hcancel, LinearMap.id_apply] using e

/-- Simultaneous character twists preserve exactly the same rational maps. -/
theorem characterTwist_colinear_iff {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c : GroupLike ℂ B)
    (dU : TauCeti.Comodule ℂ B U) (dV : TauCeti.Comodule ℂ B V)
    (f : U →ₗ[ℂ] V) :
    (letI := dU; letI := dV
     (RationalComodule.twist (V := V) c).coact.comp f =
       (f.rTensor B).comp (RationalComodule.twist (V := U) c).coact) ↔
      dV.coact.comp f = (f.rTensor B).comp dU.coact := by
  letI := dU
  letI := dV
  have hn (z : U ⊗[ℂ] B) :
      RationalComodule.shift V (c : B) (f.rTensor B z) =
        f.rTensor B (RationalComodule.shift U (c : B) z) :=
    LinearMap.congr_fun (characterShift_natural (c : B) f) z
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    apply characterShift_injective c
    exact (LinearMap.congr_fun h v).trans (hn (dU.coact v)).symm
  · intro h
    apply LinearMap.ext
    intro v
    exact (congrArg (RationalComodule.shift V (c : B))
      (LinearMap.congr_fun h v)).trans (hn (dU.coact v))

/-- Twisting by an algebraic pair character, on the original vector space. -/
abbrev pairCharacterTwist (χ : PairCharacter P) (X : PairModule.{u} P) : PairModule.{u} P :=
  X.twistCharacter χ.value (characterTwistAt X.V X.action χ.differential 1)
    χ.differential.toLinearMap
    (fun x v ↦ by
      change characterTwistAt X.V X.action χ.differential 1 x v =
        X.action x v + χ.differential x • v
      simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v)
    χ.adjoint χ.tangent

/-- The infinitesimal action adds precisely the differential of the character. -/
theorem pairCharacterTwist_action (χ : PairCharacter P) (X : PairModule.{u} P)
    (x : g) (v : X.V) :
    (pairCharacterTwist χ X).action x v = X.action x v + χ.differential x • v := by
  change characterTwistAt X.V X.action χ.differential 1 x v = _
  simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v

/-- The pair intertwiners before and after a simultaneous character twist coincide. -/
theorem pairCharacterTwist_intertwines_iff (χ : PairCharacter P)
    (X Y : PairModule.{u} P) (f : X.V →ₗ[ℂ] Y.V) :
    (pairCharacterTwist χ X).Intertwines (pairCharacterTwist χ Y) f ↔
      X.Intertwines Y f := by
  constructor
  · intro h
    refine ⟨?_, (characterTwist_colinear_iff χ.value X.coaction Y.coaction f).mp h.2⟩
    intro x v
    have e := h.1 x v
    change f ((pairCharacterTwist χ X).action x v) =
      (pairCharacterTwist χ Y).action x (f v) at e
    rw [pairCharacterTwist_action, pairCharacterTwist_action, map_add, map_smul] at e
    exact add_right_cancel e
  · intro h
    refine ⟨?_, (characterTwist_colinear_iff χ.value X.coaction Y.coaction f).mpr h.2⟩
    intro x v
    change f ((pairCharacterTwist χ X).action x v) =
      (pairCharacterTwist χ Y).action x (f v)
    rw [pairCharacterTwist_action, pairCharacterTwist_action, map_add, map_smul]
    exact congrArg (fun z ↦ z + χ.differential x • f v) (h.1 x v)

/-- A character twist preserves the irreducibility of the actual constituent. -/
theorem pairCharacterTwist_irreducible (χ : PairCharacter P) (X : PairModule.{u} P)
    (hX : X.IsIrreducible) : (pairCharacterTwist χ X).IsIrreducible :=
  PairModule.isIrreducible_twistCharacter X hX χ.value _ χ.differential.toLinearMap
    (fun x v ↦ by
      change characterTwistAt X.V X.action χ.differential 1 x v =
        X.action x v + χ.differential x • v
      simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v)
    χ.adjoint χ.tangent

/-- The same injection and quotient map exhibit the twisted selected subquotient.
No regularity assumption on an inducing parameter is required. -/
theorem pairCharacterTwist_subquotient (χ : PairCharacter P)
    (X Y N : PairModule.{u} P) (i : N.V →ₗ[ℂ] Y.V) (q : N.V →ₗ[ℂ] X.V)
    (hi : N.Intertwines Y i) (hq : N.Intertwines X q)
    (hii : Function.Injective i) (hqs : Function.Surjective q) :
    (pairCharacterTwist χ N).Intertwines (pairCharacterTwist χ Y) i ∧
      (pairCharacterTwist χ N).Intertwines (pairCharacterTwist χ X) q ∧
      Function.Injective i ∧ Function.Surjective q :=
  ⟨(pairCharacterTwist_intertwines_iff χ N Y i).mpr hi,
    (pairCharacterTwist_intertwines_iff χ N X q).mpr hq, hii, hqs⟩

end ClassicalFPP.SectionFour
