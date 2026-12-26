import ClassicalFPP.SectionSixAxisCharacters
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The exterior representation of the actual determinant-one sign subgroup. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {I : Type*} [Fintype I] [LinearOrder I]

def axisRepresentation : Representation ℂ (evenAxisSigns I) (I → ℂ) where
  toFun s :=
    { toFun w := fun i ↦ ((s.val i : ℤ) : ℂ) * w i
      map_add' w v := by ext i; simp [mul_add]
      map_smul' c w := by ext i; simp [mul_comm, mul_assoc] }
  map_one' := by ext w i; simp
  map_mul' s t := by ext w i; simp [mul_assoc]

theorem axisRepresentation_basis (s : evenAxisSigns I) (i : I) :
    axisRepresentation s (Pi.basisFun ℂ I i) =
      (((s.val i : ℤ) : ℂ)) • Pi.basisFun ℂ I i := by
  ext j
  by_cases h : j = i
  · subst j; simp [axisRepresentation, Pi.basisFun_apply]
  · simp [axisRepresentation, Pi.basisFun_apply, h]

def axisExteriorRepresentation (n : ℕ) :
    Representation ℂ (evenAxisSigns I) (⋀[ℂ]^n (I → ℂ)) where
  toFun s := exteriorPower.map n (axisRepresentation s)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' s t := by
    rw [map_mul]
    exact exteriorPower.map_comp _ _

def axisExteriorBasis (n : ℕ) :
    Module.Basis (Set.powersetCard I n) ℂ (⋀[ℂ]^n (I → ℂ)) :=
  (Pi.basisFun ℂ I).exteriorPower n

def axisCharacterScalar (S : Finset I) (s : evenAxisSigns I) : ℂ :=
  ((axisCharacter S s : ℤˣ) : ℤ)

theorem axisExteriorRepresentation_basis {n : ℕ}
    (s : evenAxisSigns I) (S : Set.powersetCard I n) :
    axisExteriorRepresentation n s (axisExteriorBasis n S) =
      axisCharacterScalar S.val s • axisExteriorBasis n S := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have hp : (∏ j : Fin n, s.val (e j)) = axisCharacter S.val s := by
    have hc : S.val.card = n := S.prop
    have hi : Finset.univ.image e = S.val := by
      simpa only [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.image_orderEmbOfFin_univ S.val hc
    change (∏ j : Fin n, s.val (e j)) = ∏ i ∈ S.val, s.val i
    rw [← Finset.prod_image e.injective.injOn, hi]
  have hp' : (∏ j : Fin n, ((s.val (e j) : ℤ) : ℂ)) = axisCharacterScalar S.val s := by
    let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
    change (∏ j : Fin n, φ (s.val (e j))) = φ (axisCharacter S.val s)
    rw [← map_prod, hp]
  have he : axisRepresentation s ∘ ((Pi.basisFun ℂ I) ∘ e) =
      fun j ↦ ((s.val (e j) : ℤ) : ℂ) • Pi.basisFun ℂ I (e j) := by
    funext j
    exact axisRepresentation_basis s (e j)
  have heig : exteriorPower.map n (axisRepresentation s)
      (exteriorPower.ιMulti ℂ n ((Pi.basisFun ℂ I) ∘ e)) =
        axisCharacterScalar S.val s • exteriorPower.ιMulti ℂ n ((Pi.basisFun ℂ I) ∘ e) := by
    rw [exteriorPower.map_apply_ιMulti, he, AlternatingMap.map_smul_univ, hp']
    rfl
  simpa only [axisExteriorRepresentation, axisExteriorBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, MonoidHom.coe_mk, e] using! heig

/-- The joint eigenspace for a prescribed axis character. -/
def axisCharacterSpace (n : ℕ) (S : Finset I) :
    Submodule ℂ (⋀[ℂ]^n (I → ℂ)) where
  carrier := {w | ∀ s : evenAxisSigns I,
    axisExteriorRepresentation n s w = axisCharacterScalar S s • w}
  zero_mem' := by intro s; simp
  add_mem' := by intro w v hw hv s; simp only [map_add, hw s, hv s, smul_add]
  smul_mem' := by intro c w hw s; simp only [map_smul, hw s, smul_smul, mul_comm]

theorem axisExterior_coord_action {n : ℕ}
    (s : evenAxisSigns I) (T : Set.powersetCard I n) (w : ⋀[ℂ]^n (I → ℂ)) :
    (axisExteriorBasis n).coord T (axisExteriorRepresentation n s w) =
      axisCharacterScalar T.val s * (axisExteriorBasis n).coord T w := by
  let b := axisExteriorBasis (I := I) n
  have h : (b.coord T).comp (axisExteriorRepresentation n s) =
      axisCharacterScalar T.val s • b.coord T := by
    apply b.ext
    intro U
    by_cases he : U = T
    · subst U
      simp [b, axisExteriorRepresentation_basis, Module.Basis.coord_apply]
    · simp [b, axisExteriorRepresentation_basis, Module.Basis.coord_apply,
        he]
  exact LinearMap.congr_fun h w

/-- Only the prescribed subset and its complement can support an exterior
vector of the prescribed sign character. -/
theorem axisCharacterSpace_support {n : ℕ} (S : Finset I)
    (w : ⋀[ℂ]^n (I → ℂ)) (hw : w ∈ axisCharacterSpace n S)
    (T : Set.powersetCard I n) (hT : (axisExteriorBasis n).coord T w ≠ 0) :
    T.val = S ∨ T.val = Sᶜ := by
  apply (axisCharacter_eq_iff T.val S).mp
  apply MonoidHom.ext
  intro s
  have h := congrArg ((axisExteriorBasis n).coord T) (hw s)
  rw [axisExterior_coord_action] at h
  simp only [map_smul, smul_eq_mul] at h
  have he : axisCharacterScalar T.val s = axisCharacterScalar S s := mul_right_cancel₀ hT h
  change (((axisCharacter T.val s : ℤˣ) : ℤ) : ℂ) =
    (((axisCharacter S s : ℤˣ) : ℤ) : ℂ) at he
  have hz : ((axisCharacter T.val s : ℤˣ) : ℤ) = ((axisCharacter S s : ℤˣ) : ℤ) := by
    exact_mod_cast he
  exact Units.ext hz

/-- Below the middle exterior degree, the prescribed axis character
occurs on exactly the line spanned by its own exterior basis vector. -/
theorem axisCharacterSpace_eq_span_below_middle {n : ℕ}
    (hn : 2 * n < Fintype.card I) (S : Set.powersetCard I n) :
    axisCharacterSpace n S.val = Submodule.span ℂ {axisExteriorBasis n S} := by
  let b := axisExteriorBasis (I := I) n
  apply le_antisymm
  · intro w hw
    have hz (T : Set.powersetCard I n) (hTS : T ≠ S) : b.coord T w = 0 := by
      by_contra h
      rcases axisCharacterSpace_support S.val w hw T h with he | he
      · exact hTS (Subtype.ext he)
      · have hc := congrArg Finset.card he
        rw [Finset.card_compl, S.prop, T.prop] at hc
        omega
    have he : w = (b.coord S w) • b S := by
      have hs := b.sum_repr w
      rw [Finset.sum_eq_single S] at hs
      · exact hs.symm
      · intro T _ hTS
        rw [← Module.Basis.coord_apply, hz T hTS, zero_smul]
      · simp
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact fun s ↦ axisExteriorRepresentation_basis s S

theorem axisCharacterScalar_compl (S : Finset I) (s : evenAxisSigns I) :
    axisCharacterScalar Sᶜ s = axisCharacterScalar S s := by
  unfold axisCharacterScalar
  rw [axisCharacter_compl]

theorem axisCharacterSpace_finrank_below_middle {n : ℕ}
    (hn : 2 * n < Fintype.card I) (S : Set.powersetCard I n) :
    Module.finrank ℂ (axisCharacterSpace n S.val) = 1 := by
  rw [axisCharacterSpace_eq_span_below_middle hn S]
  exact finrank_span_singleton ((axisExteriorBasis n).ne_zero S)

def complementaryColumn {n : ℕ} (S : Set.powersetCard I n)
    (hmid : Fintype.card I = 2 * n) : Set.powersetCard I n :=
  ⟨S.valᶜ, by
    change S.valᶜ.card = n
    have hc : S.val.card = n := S.prop
    rw [Finset.card_compl, hc, hmid]
    omega⟩

/-- At middle degree, the full character space consists of the two
complementary exterior tensors. No other exterior coordinate occurs. -/
theorem axisCharacterSpace_eq_span_middle {n : ℕ}
    (hmid : Fintype.card I = 2 * n) (S : Set.powersetCard I n) :
    axisCharacterSpace n S.val = Submodule.span ℂ
      {axisExteriorBasis n S, axisExteriorBasis n (complementaryColumn S hmid)} := by
  let b := axisExteriorBasis (I := I) n
  let C := complementaryColumn S hmid
  apply le_antisymm
  · intro w hw
    change w ∈ Submodule.span ℂ {b S, b C}
    rw [← b.sum_repr w]
    apply Submodule.sum_mem
    intro T _
    by_cases hS : T = S
    · subst T
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    by_cases hC : T = C
    · subst T
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hz : b.coord T w = 0 := by
      by_contra hn
      rcases axisCharacterSpace_support S.val w hw T hn with he | he
      · exact hS (Subtype.ext he)
      · exact hC (Subtype.ext he)
    rw [← Module.Basis.coord_apply, hz, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    intro w hw
    rcases Set.mem_insert_iff.mp hw with he | he
    · subst w
      exact fun s ↦ axisExteriorRepresentation_basis s S
    · have he' := Set.mem_singleton_iff.mp he
      subst w
      intro s
      simpa only [complementaryColumn, axisCharacterScalar_compl] using
        axisExteriorRepresentation_basis s (complementaryColumn S hmid)

end ClassicalFPP.SectionSix
