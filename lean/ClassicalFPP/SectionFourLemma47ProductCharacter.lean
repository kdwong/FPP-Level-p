import ClassicalFPP.SectionFourLemma47PlaneCharacter

/-! Separation of the reflected characters on the product of the original
planes, with the line factors and the residual compact group fixed. -/

noncomputable section

open scoped BigOperators

namespace ClassicalFPP.SectionFour

section Product

variable {J : Type*} [Fintype J] {D F : J → Type*}
    [∀ j, Group (D j)] [∀ j, Group (F j)]
    {H : Type*} [Group H]

/-- The product of the individual reflection actions, acting trivially
on the common spectator group. -/
def productReflectionAction (φ : ∀ j, F j →* MulAut (D j)) :
    (∀ j, F j) →* MulAut ((∀ j, D j) × H) where
  toFun f := (MulEquiv.piCongrRight (fun j ↦ φ j (f j))).prodCongr (MulEquiv.refl H)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Prod.ext
    · funext j
      change φ j 1 (x.1 j) = x.1 j
      rw [map_one, MulAut.one_apply]
    · rfl
  map_mul' f g := by
    apply MulEquiv.ext
    intro x
    apply Prod.ext
    · funext j
      change φ j (f j * g j) (x.1 j) = φ j (f j) (φ j (g j) (x.1 j))
      rw [map_mul, MulAut.mul_apply]
    · rfl

/-- The product character on the rotations, the lines, and the residual
compact group. -/
def productReflectionCharacter {M : Type*} [CommMonoid M] (χ : ∀ j, D j →* M) (ω : H →* M) :
    ((∀ j, D j) × H) →* M where
  toFun x := (∏ j, χ j (x.1 j)) * ω x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    ac_rfl

/-- Distinct conjugates in the individual factors imply distinct
conjugates of the product character. -/
theorem product_reflectedCharacter_injective
    (φ : ∀ j, F j →* MulAut (D j)) (χ : ∀ j, D j →* ℂ) (ω : H →* ℂ)
    (hχ : ∀ j, Function.Injective (reflectedCharacter (φ j) (χ j))) :
    Function.Injective (reflectedCharacter (productReflectionAction (H := H) φ)
      (productReflectionCharacter χ ω)) := by
  classical
  intro f g h
  funext j
  apply hχ j
  ext d
  let x : (∀ i, D i) × H := (Pi.mulSingle j d, 1)
  have he := DFunLike.congr_fun h x
  change ((∏ i, χ i (φ i (f i)⁻¹ (Pi.mulSingle j d i))) * ω 1) =
    ((∏ i, χ i (φ i (g i)⁻¹ (Pi.mulSingle j d i))) * ω 1) at he
  have hp (u : ∀ i, F i) :
      (∏ i, χ i (φ i (u i)⁻¹ (Pi.mulSingle j d i))) =
        χ j (φ j (u j)⁻¹ d) := by
    rw [Finset.prod_eq_single j]
    · rw [Pi.mulSingle_eq_same]
    · intro i _ hij
      rw [Pi.mulSingle_eq_of_ne hij, map_one, map_one]
    · simp
  change χ j (φ j (f j)⁻¹ d) = χ j (φ j (g j)⁻¹ d)
  simpa only [hp, map_one, mul_one] using he

end Product

/-- Separation of the conjugates of the distinguished character on the
actual orthogonal plane factors of the enlarged datum. The group `H`
carries the product of the line characters and the holomorphic determinant. -/
theorem lemma47_planeProduct_reflectedCharacter_injective {R : ℕ}
    {H : Type*} [Group H] (k : Fin R → ℕ) (hk : ∀ j, 0 < k j) (ω : H →* ℂ) :
    Function.Injective
      (reflectedCharacter
        (productReflectionAction (H := H) (fun _ : Fin R ↦
          RealPlane.lemma47PlaneReflectionAction))
        (productReflectionCharacter (fun j ↦ RealPlane.lemma47CircleCharacter (k j)) ω)) :=
  product_reflectedCharacter_injective _ _ _ (fun j ↦
    RealPlane.lemma47Plane_reflectedCharacter_injective (k j) (hk j))

end ClassicalFPP.SectionFour
