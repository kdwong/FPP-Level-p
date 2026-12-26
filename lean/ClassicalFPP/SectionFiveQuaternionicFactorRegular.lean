import ClassicalFPP.SectionFiveQuaternionicCompactCoroot
import ClassicalFPP.SectionFiveMinusculePositive

/-! Regular elements of standard symplectic Cartans in every rank. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem minusculeCartan_zero_subsingleton :
    Subsingleton (minusculeCartan (I := Fin 0)) := by
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i => exact Fin.elim0 i

/-- Every standard complex symplectic Cartan, including the rank-zero
Cartan, has a regular element. -/
theorem exists_minusculeRegularElement (r : ℕ) :
    ∃ x : minusculeCartan (I := Fin r),
      ∀ α : (minusculeCartan (I := Fin r)).root, (α.1 x).re ≠ 0 := by
  cases r with
  | zero =>
    letI : Subsingleton (minusculeCartan (I := Fin 0)) :=
      minusculeCartan_zero_subsingleton
    refine ⟨0, ?_⟩
    intro α
    exfalso
    have hα : α.1.toLinear = 0 := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      simp
    exact root_linear_ne_zero _ α hα
  | succ n =>
    obtain ⟨b, s, x, hroots, hpos, hregular, hpositive⟩ :=
      exists_minusculePositiveAlgebra n
    exact ⟨x, hregular⟩

/-- A regular element selecting the standard positive symplectic root
algebra in every positive rank. -/
theorem exists_minusculeStandardPositiveElement (n : ℕ) :
    ∃ x : minusculeCartan (I := Fin (n + 1)),
      (∀ α : (minusculeCartan (I := Fin (n + 1))).root,
        (α.1 x).re ≠ 0) ∧
      minusculePositiveAlgebra n =
        positiveRootSubalgebra (minusculeCartan (I := Fin (n + 1))) x := by
  obtain ⟨b, s, x, hroots, hpos, hregular, hpositive⟩ :=
    exists_minusculePositiveAlgebra n
  exact ⟨x, hregular, hpositive⟩

private def chosenMinusculeStandardPositiveElement (n : ℕ) :
    minusculeCartan (I := Fin (n + 1)) :=
  Classical.choose (exists_minusculeStandardPositiveElement n)

private theorem chosenMinusculeStandardPositiveElement_regular (n : ℕ)
    (α : (minusculeCartan (I := Fin (n + 1))).root) :
    (α.1 (chosenMinusculeStandardPositiveElement n)).re ≠ 0 :=
  (Classical.choose_spec (exists_minusculeStandardPositiveElement n)).1 α

theorem chosenMinusculeStandardPositiveElement_positiveAlgebra (n : ℕ) :
    minusculePositiveAlgebra n =
      positiveRootSubalgebra (minusculeCartan (I := Fin (n + 1)))
        (chosenMinusculeStandardPositiveElement n) :=
  (Classical.choose_spec (exists_minusculeStandardPositiveElement n)).2

/-- The selected standard positive element, with the unique rank-zero
choice when there are no roots. -/
def minusculeStandardPositiveElement :
    (r : ℕ) → minusculeCartan (I := Fin r)
  | 0 => 0
  | n + 1 => chosenMinusculeStandardPositiveElement n

theorem minusculeStandardPositiveElement_regular (r : ℕ)
    (α : (minusculeCartan (I := Fin r)).root) :
    (α.1 (minusculeStandardPositiveElement r)).re ≠ 0 := by
  cases r with
  | zero =>
    letI : Subsingleton (minusculeCartan (I := Fin 0)) :=
      minusculeCartan_zero_subsingleton
    exfalso
    have hα : α.1.toLinear = 0 := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      simp
    exact root_linear_ne_zero _ α hα
  | succ n =>
    exact chosenMinusculeStandardPositiveElement_regular n α

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The standard positive compact element on the original quaternionic
Cartan is the pair of standard positive elements of its factors. -/
def originalQuaternionicStandardPositiveElement :
    originalQuaternionicCompactCartan p q :=
  originalQuaternionicCompactPositiveElement p q
    (minusculeStandardPositiveElement p) (minusculeStandardPositiveElement q)

theorem originalQuaternionicStandardPositiveElement_regular
    (γ : (originalQuaternionicCompactCartan p q).root) :
    (γ.1 (originalQuaternionicStandardPositiveElement p q)).re ≠ 0 :=
  originalQuaternionicCompactPositiveElement_regular p q
    (minusculeStandardPositiveElement p) (minusculeStandardPositiveElement q)
    (minusculeStandardPositiveElement_regular p)
    (minusculeStandardPositiveElement_regular q) γ

set_option maxHeartbeats 8000000 in
/-- The original quaternionic compact Cartan has a regular element in
every pair of ranks, including zero ranks. -/
theorem originalQuaternionicCompact_existsRegular :
    ∃ z : originalQuaternionicCompactCartan p q,
      ∀ γ : (originalQuaternionicCompactCartan p q).root,
        (γ.1 z).re ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_minusculeRegularElement p
  obtain ⟨y, hy⟩ := exists_minusculeRegularElement q
  exact ⟨originalQuaternionicCompactPositiveElement p q x y,
    originalQuaternionicCompactPositiveElement_regular p q x y hx hy⟩

end ClassicalFPP.SectionFive
