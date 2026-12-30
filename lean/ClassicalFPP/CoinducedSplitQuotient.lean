import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Coinduced

/-! Coinduction of an inflated representation through a split quotient. -/

noncomputable section

open Representation

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

/-- A representation trivial on the kernel of a split quotient is the
pullback of its restriction to the section. -/
theorem representation_eq_inflation_of_trivial_kernel
    {k P L V : Type*} [Semiring k] [Group P] [Group L] [AddCommMonoid V] [Module k V]
    (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
    (δ : Representation k P V) (hδ : ∀ p, q p = 1 → δ p = 1) :
    δ = (δ.comp j).comp q := by
  apply MonoidHom.ext
  intro p
  change δ p = δ (j (q p))
  have hp : q (j (q p) * p⁻¹) = 1 := by
    rw [map_mul, hj, map_inv, mul_inv_cancel]
  have h := congrArg (· * δ p) (hδ _ hp)
  simpa only [← map_mul, inv_mul_cancel_right, one_mul] using h.symm

/-- If a subgroup is the inverse image of a subgroup in a split quotient,
coinduction of its inflated representation is the inflation of the
coinduced representation of the quotient. The equivalence restricts
sections to the given splitting. -/
def coinducedAlongSplitQuotient
    {k P L V : Type*} [Semiring k] [Group P] [Group L] [AddCommMonoid V] [Module k V]
    (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
    (D : Subgroup L) (δ : Representation k D V) :
    let B := D.comap q
    let qD := (q.comp B.subtype).codRestrict D (fun b ↦ b.property)
    (coind B.subtype (δ.comp qD)).Equiv ((coind D.subtype δ).comp q) := by
  intro B qD
  have hF (F : coindV B.subtype (δ.comp qD)) (p : P) :
      F.val (j (q p)) = F.val p := by
    have hker : q (j (q p) * p⁻¹) = 1 := by
      rw [map_mul, hj, map_inv, mul_inv_cancel]
    let b : B := ⟨j (q p) * p⁻¹, show q (j (q p) * p⁻¹) ∈ D by rw [hker]; exact D.one_mem⟩
    have hb : qD b = 1 := Subtype.ext hker
    have hp : b.val * p = j (q p) := inv_mul_cancel_right (j (q p)) p
    have he := F.property b p
    change F.val (b.val * p) = δ (qD b) (F.val p) at he
    simpa only [hp, hb, map_one, Module.End.one_apply] using he
  let E : coindV B.subtype (δ.comp qD) ≃ₗ[k] coindV D.subtype δ :=
    { toFun := fun F ↦ ⟨fun l ↦ F.val (j l), by
        intro d l
        let b : B := ⟨j d.val, show q (j d.val) ∈ D by rw [hj]; exact d.property⟩
        have hb : qD b = d := Subtype.ext (hj d.val)
        have h := F.property b (j l)
        change F.val (j d.val * j l) = δ (qD b) (F.val (j l)) at h
        change F.val (j (d.val * l)) = _
        rw [map_mul, h, hb]⟩
      invFun := fun F ↦ ⟨fun p ↦ F.val (q p), by
        intro b p
        have h := F.property (qD b) (q p)
        change F.val (q (b.val * p)) = δ (qD b) (F.val (q p))
        rw [map_mul]
        exact h⟩
      left_inv := fun F ↦ Subtype.ext (funext (hF F))
      right_inv := fun F ↦ Subtype.ext (funext fun l ↦ congrArg F.val (hj l))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Representation.Equiv.mk E (fun p ↦ ?_)
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext l
  change F.val (j l * p) = F.val (j (l * q p))
  have h := hF F (j l * p)
  rw [map_mul, hj] at h
  exact h.symm



section Transport

variable {k P L V W : Type*} [Semiring k] [Group P] [Group L]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
  (D : Subgroup L) (D' : Subgroup L) (δ : Representation k D V) (δ' : Representation k D' W)

local notation "B" => D.comap q
local notation "B'" => D'.comap q
local notation "qD" => (q.comp (B).subtype).codRestrict D (fun b ↦ b.property)
local notation "qD'" => (q.comp (B').subtype).codRestrict D' (fun b ↦ b.property)
local notation "E" => coinducedAlongSplitQuotient q j hj D δ
local notation "E'" => coinducedAlongSplitQuotient q j hj D' δ'

/-- Transport a quotient intertwiner to the coinduced realizations of
the inflated representations. -/
def coinducedSplitQuotientMap
    (T : (coind D.subtype δ).IntertwiningMap (coind D'.subtype δ')) :
    (coind (B).subtype (δ.comp qD)).IntertwiningMap
      (coind (B').subtype (δ'.comp qD')) :=
  let T₀ : Representation.IntertwiningMap ((coind D.subtype δ).comp q) ((coind D'.subtype δ').comp q) :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun p ↦ T.isIntertwining' (q p) }
  (E').symm.toIntertwiningMap.comp (T₀.comp (E).toIntertwiningMap)

/-- Evaluation of the transported map is evaluation of the quotient
intertwiner at the projected group point. Its source restricts to the
specified section of the quotient. -/
theorem coinducedSplitQuotientMap_apply
    (T : (coind D.subtype δ).IntertwiningMap (coind D'.subtype δ'))
    (F : coindV (B).subtype (δ.comp qD)) (p : P) :
    (coinducedSplitQuotientMap q j hj D D' δ δ' T F).val p =
      (T (E F)).val (q p) := rfl

theorem coinducedAlongSplitQuotient_apply
    (F : coindV (B).subtype (δ.comp qD)) (l : L) :
    (E F).val l = F.val (j l) := rfl

end Transport

end ClassicalFPP
