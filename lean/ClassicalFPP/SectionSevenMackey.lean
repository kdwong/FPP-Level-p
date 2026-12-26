import ClassicalFPP.SectionSevenParity

/-! Mackey restriction in the index-two case of Lemma 7.5. -/

noncomputable section
open Representation Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace Orientation
variable {G P Y : Type*} [Group G] [Group P] [AddCommGroup Y] [Module ℂ Y]
    (χ : G →* ℤˣ) (j : P →* G) (σ : Representation ℂ P Y)

/-- The map of the two positive components. -/
def positive : (χ.comp j).ker →* χ.ker where
  toFun p := ⟨j p, p.property⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' _ _ := Subtype.ext (map_mul j _ _)

variable {χ j σ} (p : P) (hp : χ (j p) = -1)

include hp in
theorem factor (g : G) : ∃ a : P, ∃ b : χ.ker, j a * b.val = g := by
  rcases Int.units_eq_one_or (χ g) with h | h
  · exact ⟨1, ⟨g, h⟩, by simp⟩
  have h₁ : χ (j p⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, map_inv, hp, h, inv_mul_cancel]
  exact ⟨p, ⟨j p⁻¹ * g, h₁⟩, by simp⟩

include hp in
/-- Equivariance under the positive parabolic is the only condition
for extension from the positive component. -/
theorem extension (f : χ.ker → Y)
    (hf : ∀ a : (χ.comp j).ker, ∀ b, f (positive χ j a * b) = σ a.val (f b)) :
    ∃! F : coindV j σ, ∀ b : χ.ker, F.val b = f b := by
  choose u v he using factor p hp
  let F (g : G) := σ (u g) (f (v g))
  have heq (a : P) (b : χ.ker) (g : G) (h : j a * b.val = g) :
      F g = σ a (f b) := by
    have hm : χ (j a) = χ (j (u g)) := by
      have ha := congrArg χ (h.trans (he g).symm)
      rwa [map_mul, map_mul, show χ b.val = 1 from b.property,
        show χ (v g).val = 1 from (v g).property, mul_one, mul_one] at ha
    let d : (χ.comp j).ker := ⟨(u g)⁻¹ * a, by
      show χ (j (_ * _)) = 1
      rw [map_mul, map_inv, map_mul, map_inv, hm, inv_mul_cancel]⟩
    have hd : positive χ j d * b = v g := by
      apply Subtype.ext
      change j ((u g)⁻¹ * a) * b.val = (v g).val
      rw [map_mul, map_inv, mul_assoc, h, inv_mul_eq_iff_eq_mul, he]
    change σ (u g) (f (v g)) = _
    rw [← hd, hf, ← Module.End.mul_apply, ← map_mul]
    change σ (u g * ((u g)⁻¹ * a)) _ = _
    rw [mul_inv_cancel_left]
  have hc : F ∈ coindV j σ := by
    intro a g
    change F (j a * g) = σ a (F g)
    rw [heq (a * u g) (v g) _ (by rw [map_mul, mul_assoc, he]), map_mul,
      Module.End.mul_apply]
  refine ⟨⟨F, hc⟩, fun b ↦ ?_, ?_⟩
  · exact (heq 1 b b.val (by simp)).trans (by simp)
  intro F' h
  apply Subtype.ext
  funext g
  change F'.val g = F g
  calc
    F'.val g = F'.val (j (u g) * (v g).val) := congrArg F'.val (he g).symm
    _ = σ (u g) (f (v g)) := by rw [F'.property, h]
    _ = F g := rfl

variable (A : Orientation (χ.comp j) σ) (ε : ℂ)

/-- Restriction to the identity component on an orientation
summand, as a homomorphism of representations. -/
def atPositive (p : P) (hp : χ (j p) = -1) :
    ((onSections j σ A).part ε).toRepresentation.IntertwiningMap
      (coind (positive χ j) (A.part ε).toRepresentation) where
  toLinearMap :=
    { toFun := fun f ↦
        ⟨fun g ↦ ⟨f.val.val g, (onSections_iff j σ A p hp ε f.val).mp f.property g⟩,
          fun a g ↦ Subtype.ext (f.val.property a.val g.val)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  isIntertwining' _ := rfl

/-- The parabolic meets both components. Restriction of the
orientation eigenspace identifies it with induction from the
corresponding orientation of the positive inducing group. -/
def mackey (p : P) (hp : χ (j p) = -1) :
    ((onSections j σ A).part ε).toRepresentation.Equiv
      (coind (positive χ j) (A.part ε).toRepresentation) := by
  apply (atPositive A ε p hp).ofBijective
  constructor
  · intro f g hfg
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨a, b, rfl⟩ := factor p hp x
    have hb : f.val.val b = g.val.val b :=
      congrArg (fun z : coindV (positive χ j) (A.part ε).toRepresentation ↦ (z.val b).val) hfg
    rw [f.val.property, g.val.property, hb]
  intro f
  obtain ⟨F, h, _⟩ := extension (σ := σ) p hp (fun b ↦ (f.val b).val)
    (fun a b ↦ congrArg Subtype.val (f.property a b))
  have hF : F ∈ ((onSections j σ A).part ε).toSubmodule := by
    apply (onSections_iff j σ A p hp ε F).mpr
    intro b
    rw [h]
    exact (f.val b).property
  exact ⟨⟨F, hF⟩, Subtype.ext (funext fun b ↦ Subtype.ext (h b))⟩

end Orientation
end ClassicalFPP.SectionSeven
