import ClassicalFPP.SectionFiveQuaternionicCompactRoots

/-! Regular positive elements on the original quaternionic compact Cartan. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The pair of prescribed factor elements, regarded as an element of
the original compact Cartan. -/
def originalQuaternionicCompactPositiveElement (x : H) (y : J) : T :=
  (originalQuaternionicCompactCartanEquiv p q).symm (x, y)

theorem originalQuaternionicCompactRoot_inl_apply
    (α : (H).root) (z : T) :
    (originalQuaternionicCompactRootEquiv p q (.inl α)).val z =
      α.val (originalQuaternionicCompactCartanEquiv p q z).1 := by
  have he := LinearMap.congr_fun
    (originalQuaternionicCompactRootEquiv_inl_toLinear p q α) z
  change _ = α.val (originalQuaternionicCompactCartanEquiv p q z).1 + 0 at he
  exact he.trans (add_zero _)

theorem originalQuaternionicCompactRoot_inr_apply
    (β : (J).root) (z : T) :
    (originalQuaternionicCompactRootEquiv p q (.inr β)).val z =
      β.val (originalQuaternionicCompactCartanEquiv p q z).2 := by
  have he := LinearMap.congr_fun
    (originalQuaternionicCompactRootEquiv_inr_toLinear p q β) z
  change _ = 0 + β.val (originalQuaternionicCompactCartanEquiv p q z).2 at he
  exact he.trans (zero_add _)

/-- Regularity on both factors implies regularity on the original
quaternionic compact Cartan. -/
theorem originalQuaternionicCompactPositiveElement_regular
    (x : H) (y : J)
    (hx : ∀ α : (H).root, (α.val x).re ≠ 0)
    (hy : ∀ β : (J).root, (β.val y).re ≠ 0)
    (γ : (T).root) :
    (γ.val (originalQuaternionicCompactPositiveElement p q x y)).re ≠ 0 := by
  obtain ⟨r, rfl⟩ := (originalQuaternionicCompactRootEquiv p q).surjective γ
  cases r with
  | inl α =>
    rw [originalQuaternionicCompactRoot_inl_apply]
    change (α.val ((originalQuaternionicCompactCartanEquiv p q)
      ((originalQuaternionicCompactCartanEquiv p q).symm (x, y))).1).re ≠ 0
    rw [LieEquiv.apply_symm_apply]
    exact hx α
  | inr β =>
    rw [originalQuaternionicCompactRoot_inr_apply]
    change (β.val ((originalQuaternionicCompactCartanEquiv p q)
      ((originalQuaternionicCompactCartanEquiv p q).symm (x, y))).2).re ≠ 0
    rw [LieEquiv.apply_symm_apply]
    exact hy β

end ClassicalFPP.SectionFive
