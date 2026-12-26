import ClassicalFPP.SectionFiveQuaternionicCompactCartan
import ClassicalFPP.ProductCompactRoots

/-! The roots of the original quaternionic compact Cartan are the roots of its two factors. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- A pair of factor weights determines a weight on the original
quaternionic compact Cartan. -/
def originalQuaternionicCompactWeightEquiv :
    (Module.Dual ℂ H × Module.Dual ℂ J) ≃ₗ[ℂ] Module.Dual ℂ T :=
  (Module.dualProdDualEquivDual ℂ H J).trans
    (originalQuaternionicCompactCartanEquiv p q).toLinearEquiv.dualMap

theorem originalQuaternionicCompactWeightEquiv_apply
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (z : T) :
    originalQuaternionicCompactWeightEquiv p q (α, β) z =
      α (originalQuaternionicCompactCartanEquiv p q z).1 +
        β (originalQuaternionicCompactCartanEquiv p q z).2 := rfl

/-- The root space for a pair of weights is supported in the factor
on which its weight is nonzero. -/
theorem originalQuaternionicCompactRootSpace_iff
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (x : (P).k) :
    x ∈ rootSpace T (originalQuaternionicCompactWeightEquiv p q (α, β)) ↔
      ((originalQuaternionicCompactLieEquiv p q x).1 ∈ rootSpace H α ∧
        (β ≠ 0 → (originalQuaternionicCompactLieEquiv p q x).1 = 0)) ∧
      ((originalQuaternionicCompactLieEquiv p q x).2 ∈ rootSpace J β ∧
        (α ≠ 0 → (originalQuaternionicCompactLieEquiv p q x).2 = 0)) :=
  rootspace_split_iff T H J (originalQuaternionicCompactLieEquiv p q)
    (originalQuaternionicCompactCartanEquiv p q)
    (fun z => rfl) α β x

/-- A pair of weights is a root precisely when one component is a root
and the other component vanishes. -/
theorem originalQuaternionicCompactRootSpace_ne_bot_iff
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
    rootSpace T (originalQuaternionicCompactWeightEquiv p q (α, β)) ≠ ⊥ ↔
      (rootSpace H α ≠ ⊥ ∧ β = 0) ∨ (rootSpace J β ≠ ⊥ ∧ α = 0) :=
  rootspace_nonzero_iff T H J (originalQuaternionicCompactLieEquiv p q)
    (originalQuaternionicCompactCartanEquiv p q)
    (fun z => rfl) α β

/-- A root of either compact symplectic factor gives a root of the
original quaternionic compact Cartan. -/
def originalQuaternionicCompactRootMap : ((H).root ⊕ (J).root) → (T).root
  | .inl α => by
      let W := originalQuaternionicCompactWeightEquiv p q
      refine rootOfLinear T (W (α.val.toLinear, 0)) ?_ ?_
      · exact (originalQuaternionicCompactRootSpace_ne_bot_iff p q _ _).mpr
          (Or.inl ⟨α.val.genWeightSpace_ne_bot, rfl⟩)
      · intro he
        have hp := W.injective (he.trans W.map_zero.symm)
        exact root_linear_ne_zero H α (congrArg Prod.fst hp)
  | .inr β => by
      let W := originalQuaternionicCompactWeightEquiv p q
      refine rootOfLinear T (W (0, β.val.toLinear)) ?_ ?_
      · exact (originalQuaternionicCompactRootSpace_ne_bot_iff p q _ _).mpr
          (Or.inr ⟨β.val.genWeightSpace_ne_bot, rfl⟩)
      · intro he
        have hp := W.injective (he.trans W.map_zero.symm)
        exact root_linear_ne_zero J β (congrArg Prod.snd hp)

theorem originalQuaternionicCompactRootMap_inl_toLinear (α : (H).root) :
    (originalQuaternionicCompactRootMap p q (.inl α)).val.toLinear =
      originalQuaternionicCompactWeightEquiv p q (α.val.toLinear, 0) := by
  ext z
  rfl

theorem originalQuaternionicCompactRootMap_inr_toLinear (β : (J).root) :
    (originalQuaternionicCompactRootMap p q (.inr β)).val.toLinear =
      originalQuaternionicCompactWeightEquiv p q (0, β.val.toLinear) := by
  ext z
  rfl

/-- Every root of the original quaternionic compact Cartan belongs to
exactly one of the two symplectic factors. -/
def originalQuaternionicCompactRootEquiv : ((H).root ⊕ (J).root) ≃ (T).root := by
  let W := originalQuaternionicCompactWeightEquiv p q
  apply Equiv.ofBijective (originalQuaternionicCompactRootMap p q)
  constructor
  · intro a b hab
    have he := congrArg (fun r : (T).root => r.val.toLinear) hab
    cases a with
    | inl α =>
      cases b with
      | inl β =>
        simp only [originalQuaternionicCompactRootMap_inl_toLinear] at he
        exact congrArg Sum.inl (root_ext_linear H (congrArg Prod.fst (W.injective he)))
      | inr β =>
        simp only [originalQuaternionicCompactRootMap_inl_toLinear,
          originalQuaternionicCompactRootMap_inr_toLinear] at he
        exact False.elim (root_linear_ne_zero H α (congrArg Prod.fst (W.injective he)))
    | inr α =>
      cases b with
      | inl β =>
        simp only [originalQuaternionicCompactRootMap_inl_toLinear,
          originalQuaternionicCompactRootMap_inr_toLinear] at he
        exact False.elim (root_linear_ne_zero J α (congrArg Prod.snd (W.injective he)))
      | inr β =>
        simp only [originalQuaternionicCompactRootMap_inr_toLinear] at he
        exact congrArg Sum.inr (root_ext_linear J (congrArg Prod.snd (W.injective he)))
  · intro γ
    obtain ⟨⟨α, β⟩, he⟩ := W.surjective γ.val.toLinear
    have hroot : rootSpace T (W (α, β)) ≠ ⊥ := by
      rw [he]
      exact γ.val.genWeightSpace_ne_bot
    rcases (originalQuaternionicCompactRootSpace_ne_bot_iff p q α β).mp hroot with
      ⟨hα, hβ⟩ | ⟨hβ, hα⟩
    · have hα0 : α ≠ 0 := by
        intro hz
        apply root_linear_ne_zero _ γ
        rw [← he, hz, hβ]
        change W (0 : Module.Dual ℂ H × Module.Dual ℂ J) = 0
        exact W.map_zero
      refine ⟨.inl (rootOfLinear H α hα hα0), ?_⟩
      apply root_ext_linear
      rw [originalQuaternionicCompactRootMap_inl_toLinear]
      change W (α, 0) = γ.val.toLinear
      simpa only [hβ] using he
    · have hβ0 : β ≠ 0 := by
        intro hz
        apply root_linear_ne_zero _ γ
        rw [← he, hz, hα]
        change W (0 : Module.Dual ℂ H × Module.Dual ℂ J) = 0
        exact W.map_zero
      refine ⟨.inr (rootOfLinear J β hβ hβ0), ?_⟩
      apply root_ext_linear
      rw [originalQuaternionicCompactRootMap_inr_toLinear]
      change W (0, β) = γ.val.toLinear
      simpa only [hα] using he

theorem originalQuaternionicCompactRootEquiv_inl_toLinear (α : (H).root) :
    (originalQuaternionicCompactRootEquiv p q (.inl α)).val.toLinear =
      originalQuaternionicCompactWeightEquiv p q (α.val.toLinear, 0) :=
  originalQuaternionicCompactRootMap_inl_toLinear p q α

theorem originalQuaternionicCompactRootEquiv_inr_toLinear (β : (J).root) :
    (originalQuaternionicCompactRootEquiv p q (.inr β)).val.toLinear =
      originalQuaternionicCompactWeightEquiv p q (0, β.val.toLinear) :=
  originalQuaternionicCompactRootMap_inr_toLinear p q β

end ClassicalFPP.SectionFive
