import ClassicalFPP.PairCharacterTwist
import ClassicalFPP.PairCategory
import ClassicalFPP.RationalPoints
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import SharedGK.InverseCharacter

/-! Character twists and their inverses for an algebraic pair. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

open GKModule RationalComodule

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates B g}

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
abbrev pairCharacterTwist (χ : PairCharacter P) (X : GKModule.{u} P) : GKModule.{u} P :=
  X.twistCharacter χ.value (characterTwistAt X.V X.action χ.differential 1)
    χ.differential.toLinearMap
    (fun x v ↦ by
      change characterTwistAt X.V X.action χ.differential 1 x v =
        X.action x v + χ.differential x • v
      simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v)
    χ.adjoint χ.tangent

/-- The infinitesimal action adds precisely the differential of the character. -/
theorem pairCharacterTwist_action (χ : PairCharacter P) (X : GKModule.{u} P)
    (x : g) (v : X.V) :
    (pairCharacterTwist χ X).action x v = X.action x v + χ.differential x • v := by
  change characterTwistAt X.V X.action χ.differential 1 x v = _
  simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v

/-- The pair intertwiners before and after a simultaneous character twist coincide. -/
theorem pairCharacterTwist_intertwines_iff (χ : PairCharacter P)
    (X Y : GKModule.{u} P) (f : X.V →ₗ[ℂ] Y.V) :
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

/-- A character twist multiplies the actual point action by its scalar value. -/
theorem pairCharacterTwist_atPoint (χ : PairCharacter P) (X : GKModule.{u} P)
    (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (pairCharacterTwist χ X).coaction v =
      p (χ.value : B) • atPoint p X.coaction v := by
  change LinearMap.tensorComponent p.toLinearMap
    (shift X.V (χ.value : B) (X.coact v)) =
      p (χ.value : B) • LinearMap.tensorComponent p.toLinearMap (X.coact v)
  generalize X.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

/-- Character twisting on the category of algebraic joint modules. -/
def characterTwistFunctor (χ : PairCharacter P) :
    GKModule.{u} P ⥤ GKModule.{u} P where
  obj := pairCharacterTwist χ
  map {X Y} f := GKModule.ofMap (GKModule.linearMap (X := X) (Y := Y) f)
    ((pairCharacterTwist_intertwines_iff χ _ _ _).mpr (GKModule.morphism_intertwines f))
  map_id _ := GKModule.hom_ext rfl
  map_comp _ _ := GKModule.hom_ext rfl

instance (χ : PairCharacter P) :
    (characterTwistFunctor χ).Additive where
  map_add := by intros; apply GKModule.hom_ext; rfl

private theorem pairCharacterTwist_cancel_coact (χ ψ : PairCharacter P)
    (hc : (χ.value : B) * (ψ.value : B) = 1) (X : GKModule.{u} P) :
    (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact = X.coact := by
  apply LinearMap.ext
  intro v
  change RationalComodule.shift X.V (ψ.value : B)
    (RationalComodule.shift X.V (χ.value : B) (X.coact v)) = X.coact v
  generalize X.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v b =>
    change v ⊗ₜ[ℂ] ((b * (χ.value : B)) * (ψ.value : B)) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, hc, mul_one]

/-- The identity maps identify a double twist with the original joint module. -/
theorem pairCharacterTwist_cancel_intertwines (χ ψ : PairCharacter P)
    (hc : (χ.value : B) * (ψ.value : B) = 1)
    (hd : ∀ x, χ.differential x + ψ.differential x = 0) (X : GKModule.{u} P) :
    (pairCharacterTwist ψ (pairCharacterTwist χ X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist ψ (pairCharacterTwist χ X)) LinearMap.id := by
  have ha (x : g) (v : X.V) :
      (pairCharacterTwist ψ (pairCharacterTwist χ X)).action x v = X.action x v := by
    rw [pairCharacterTwist_action, pairCharacterTwist_action, add_assoc, ← add_smul,
      hd, zero_smul, add_zero]
  have hco := pairCharacterTwist_cancel_coact χ ψ hc X
  constructor
  · refine ⟨?_, ?_⟩
    · intro x v
      exact ha x v
    · change X.coact.comp LinearMap.id = (LinearMap.id.rTensor B).comp
        (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact
      rw [hco, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]
  · refine ⟨?_, ?_⟩
    · intro x v
      exact (ha x v).symm
    · change (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact.comp LinearMap.id =
        (LinearMap.id.rTensor B).comp X.coact
      rw [hco, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]

/-- Twisting and then untwisting retains the original vector space and both actions. -/
theorem pairCharacterTwist_inverse_intertwines (χ : PairCharacter P) (X : GKModule.{u} P) :
    (pairCharacterTwist (inversePairCharacter χ) (pairCharacterTwist χ X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist (inversePairCharacter χ) (pairCharacterTwist χ X)) LinearMap.id :=
  pairCharacterTwist_cancel_intertwines χ (inversePairCharacter χ)
    χ.value.isGroupLikeElem_val.mul_antipode_cancel (fun _ ↦ add_neg_cancel _) X

/-- Untwisting and then twisting gives the same identity correspondence. -/
theorem pairCharacterTwist_reverse_inverse_intertwines (χ : PairCharacter P) (X : GKModule.{u} P) :
    (pairCharacterTwist χ (pairCharacterTwist (inversePairCharacter χ) X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist χ (pairCharacterTwist (inversePairCharacter χ) X)) LinearMap.id :=
  pairCharacterTwist_cancel_intertwines (inversePairCharacter χ) χ
    χ.value.isGroupLikeElem_val.antipode_mul_cancel (fun _ ↦ neg_add_cancel _) X

/-- Tensoring by the inverse character is inverse to the given twist. -/
def untwistEquivalence (χ : PairCharacter P) : (GKModule.{u} P) ≌ (GKModule.{u} P) where
  functor := characterTwistFunctor (inversePairCharacter χ)
  inverse := characterTwistFunctor χ
  unitIso := NatIso.ofComponents (fun Z ↦
    isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V)
      (pairCharacterTwist_reverse_inverse_intertwines (χ) Z).2)
    (fun _ ↦ hom_ext rfl)
  counitIso := NatIso.ofComponents (fun Z ↦
    isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V)
      (pairCharacterTwist_inverse_intertwines (χ) Z).1)
    (fun _ ↦ hom_ext rfl)
  functor_unitIso_comp _ := hom_ext rfl

end ClassicalFPP
