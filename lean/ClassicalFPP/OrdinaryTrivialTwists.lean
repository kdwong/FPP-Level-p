import SharedGK.Modules.Basic
import ClassicalFPP.InducingFibreTwists

/-! Addition of characters with trivial compact value on a common module. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]

private theorem iso_of_actions {X Y : Representations.{u} P}
    (f : X.V →ₗ[ℂ] Y.V) (hc : ∀ k v, f (X.compactAction k v) = Y.compactAction k (f v))
    (hl : ∀ x v, f (X.lieAction x v) = Y.lieAction x (f v)) (hb : Function.Bijective f) :
    ∃ e : X ≅ Y, GK.linear e.hom = f :=
  ⟨Representations.isoOfBijective (GK.ofLinear f hc hl) hb,rfl⟩

private theorem twist_add_action (V : Representations.{u} P) (χ χ' ζ : PairCharacter P)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ.differential x)
    (x : g) (z : V.V) :
    (pairCharacterTwist ζ (pairCharacterTwist χ V)).action x z =
      (pairCharacterTwist χ' V).action x z := by
  rw [pairCharacterTwist_action,pairCharacterTwist_action,pairCharacterTwist_action,
    hd,add_smul,add_assoc]

private theorem compact_at_one (V : Representations.{u} P) (χ : PairCharacter P)
    (hχ : (χ.value : A) = 1) (k : R.K) (v : V.V) :
    (pairCharacterTwist χ V).compactAction k v = V.compactAction k v := by
  let F (c : TauCeti.Comodule ℂ A V.V) := R.action c k v
  have h (X : Representations.{u} P) (z : X.V) :
      R.action X.coaction k z = X.compactAction k z :=
    LinearMap.congr_fun (DFunLike.congr_fun (Representations.action_coaction X) k) z
  exact (h (pairCharacterTwist χ V) v).symm.trans
    ((congrArg F (twist_coaction_of_compact_value_one χ V hχ)).trans (h V v))

private theorem twist_add_compact (V : Representations.{u} P) (χ χ' ζ : PairCharacter P)
    (hχ : (χ.value : A) = 1) (hχ' : (χ'.value : A) = 1) (hζ : (ζ.value : A) = 1)
    (k : R.K) (v : V.V) :
    (pairCharacterTwist ζ (pairCharacterTwist χ V)).compactAction k v =
      (pairCharacterTwist χ' V).compactAction k v :=
  (compact_at_one (pairCharacterTwist χ V) ζ hζ k v).trans
    ((compact_at_one V χ hχ k v).trans (compact_at_one V χ' hχ' k v).symm)

/-- The identity is equivariant when the differential of the second
character equals the sum of the two successive twists. -/
theorem trivial_twists_iso (V : Representations.{u} P) (χ χ' ζ : PairCharacter P)
    (hχ : (χ.value : A) = 1) (hχ' : (χ'.value : A) = 1) (hζ : (ζ.value : A) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ.differential x) :
    ∃ e : pairCharacterTwist ζ (pairCharacterTwist χ V) ≅ pairCharacterTwist χ' V,
      Representations.linearMap e.hom = (LinearMap.id : V.V →ₗ[ℂ] V.V) := by
  exact iso_of_actions (X := pairCharacterTwist ζ (pairCharacterTwist χ V))
    (Y := pairCharacterTwist χ' V) (LinearMap.id : V.V →ₗ[ℂ] V.V)
    (twist_add_compact V χ χ' ζ hχ hχ' hζ) (twist_add_action V χ χ' ζ hd) Function.bijective_id

end ClassicalFPP.OrdinaryInduction.NormalizedData
