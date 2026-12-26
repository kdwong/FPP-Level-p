import ClassicalFPP.ZuckermanRelativeCounitHomotopy
import ClassicalFPP.FirstQuadrantPairTotal
import Mathlib.Algebra.BigOperators.NatAntidiagonal

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace ClassicalFPP

/-- The sign correcting the exterior differential in the comparison
between the complex of morphisms and the total complex. -/
def resolvingExteriorSign : ℕ → ℤˣ
  | 0 => 1
  | a + 1 => ((a + 1 : ℕ) : ℤ).negOnePow * resolvingExteriorSign a

/-- Multiplying the Hom-complex precomposition sign by the sign for the
target exterior degree gives the signed vertical differential. -/
theorem resolvingExteriorSign_vertical (p a : ℕ) :
    resolvingExteriorSign (a + 1) * ((p : ℤ) + (a + 1 : ℕ)).negOnePow =
      (p : ℤ).negOnePow * resolvingExteriorSign a := by
  rw [resolvingExteriorSign, Int.negOnePow_add]
  let x := ((a + 1 : ℕ) : ℤ).negOnePow
  let y := (p : ℤ).negOnePow
  let z := resolvingExteriorSign a
  change (x * z) * (y * x) = y * z
  calc
    (x * z) * (y * x) = (x * x) * (y * z) := by ac_rfl
    _ = y * z := by rw [Int.units_mul_self, one_mul]

/-- At a bidegree with two predecessors, the signed image of the Hom
differential is the sum of the horizontal and vertical differentials. -/
theorem signed_resolvingDifferential_component
    {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (E : X →ₗ[ℂ] Y)
    (p a : ℕ) (x y : X) :
    resolvingExteriorSign (a + 1) •
      E (x + ((p : ℤ) + (a + 1 : ℕ)).negOnePow • y) =
    resolvingExteriorSign (a + 1) • E x +
      (p : ℤ).negOnePow • (resolvingExteriorSign a • E y) := by
  have he (u : ℤˣ) : E (u • y) = u • E y := by
    exact map_zsmul E (u : ℤ) y
  rw [map_add, he, smul_add, smul_smul, smul_smul,
    resolvingExteriorSign_vertical]

/-- The component of the Hom differential at negative projective degree
and nonnegative resolving degree. The formula includes both endpoints,
where one of the indicated compositions has a zero term. -/
private theorem homComplex_δ_resolvingComponent_of_succ
    {C : Type*} [Category C] [Preadditive C] {J I : CochainComplex C ℤ}
    (k m : ℤ) (hkm : k + 1 = m) (z : Cochain J I k) (p a : ℕ) (h : (p : ℤ) + a = m) :
    (δ k m z).v (-(a : ℤ)) p (by omega) =
      z.v (-(a : ℤ)) ((p : ℤ) - 1) (by omega) ≫ I.d ((p : ℤ) - 1) p +
      m.negOnePow • (J.d (-(a : ℤ)) (-(a : ℤ) + 1) ≫
        z.v (-(a : ℤ) + 1) p (by omega)) := by
  rw [δ_v k m hkm z (-(a : ℤ)) p (by omega)
    ((p : ℤ) - 1) (-(a : ℤ) + 1) rfl rfl]

theorem homComplex_δ_resolvingComponent
    {C : Type*} [Category C] [Preadditive C] {J I : CochainComplex C ℤ}
    (m : ℤ) (z : Cochain J I (m - 1)) (p a : ℕ) (h : (p : ℤ) + a = m) :
    (δ (m - 1) m z).v (-(a : ℤ)) p (by omega) =
      z.v (-(a : ℤ)) ((p : ℤ) - 1) (by omega) ≫ I.d ((p : ℤ) - 1) p +
      m.negOnePow • (J.d (-(a : ℤ)) (-(a : ℤ) + 1) ≫
        z.v (-(a : ℤ) + 1) p (by omega)) :=
  homComplex_δ_resolvingComponent_of_succ (m - 1) m (by omega) z p a h

section NativeResolutionComponents

variable {C : Type*} [Category C] [Abelian C] {X Y : C}
  (J : ProjectiveResolution X) (I : InjectiveResolution Y)

local notation "HC" => fun n : ℤ ↦ Cochain J.cochainComplex I.cochainComplex n

/-- The component of a morphism cochain as a map between the corresponding
terms of the original projective and injective resolutions. -/
def resolvingHomComponent {n : ℤ} (z : HC n) (p a : ℕ) (h : (p : ℤ) + a = n) :
    J.complex.X a ⟶ I.cocomplex.X p :=
  (J.cochainComplexXIso (-(a : ℤ)) a rfl).inv ≫ z.v (-(a : ℤ)) p (by omega) ≫
    (I.cochainComplexXIso p p rfl).hom

local notation "c" => resolvingHomComponent J I

/-- The horizontal component comes from the preceding injective term. -/
def resolvingHomHorizontal {n : ℕ} (z : HC n) :
    ∀ (p a : ℕ), p + a = n + 1 → (J.complex.X a ⟶ I.cocomplex.X p)
  | 0, _, _ => 0
  | p + 1, a, h => c z p a (by omega) ≫ I.cocomplex.d p (p + 1)

/-- The unsigned vertical component comes from the preceding projective term. -/
def resolvingHomVertical {n : ℕ} (z : HC n) :
    ∀ (p a : ℕ), p + a = n + 1 → (J.complex.X a ⟶ I.cocomplex.X p)
  | _, 0, _ => 0
  | p, a + 1, h => J.complex.d (a + 1) a ≫ c z p a (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- The Hom differential on the native resolutions is the horizontal
component plus the signed vertical component. -/
theorem resolvingHomComponent_d {n : ℕ} (z : HC n) (p a : ℕ) (h : p + a = n + 1) :
    c (δ n (n + 1) z) p a (by omega) =
      resolvingHomHorizontal J I z p a h +
        ((n + 1 : ℕ) : ℤ).negOnePow • resolvingHomVertical J I z p a h := by
  cases p with
  | zero =>
      have hz : IsZero (I.cochainComplex.X (-1)) :=
        CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 (-1) (by decide)
      cases a with
      | zero => omega
      | succ a =>
          unfold resolvingHomComponent resolvingHomHorizontal resolvingHomVertical
          rw [δ_v (n : ℤ) ((n : ℤ) + 1) rfl z (-(↑(a + 1) : ℤ)) (↑(0 : ℕ)) (by omega)
            (-1) (-(a : ℤ)) (by norm_num) (by omega)]
          have hv : z.v (-(↑(a + 1) : ℤ)) (-1) (by omega) = 0 := hz.eq_of_tgt _ _
          rw [hv, zero_comp, zero_add, J.cochainComplex_d _ _ (a + 1) a rfl rfl]
          simp only [resolvingHomHorizontal, resolvingHomVertical, resolvingHomComponent,
            Category.assoc, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
            Nat.cast_succ, Nat.cast_zero, Iso.inv_hom_id_assoc, zero_add]
  | succ p =>
      cases a with
      | zero =>
          have hz : IsZero (J.cochainComplex.X 1) :=
            CochainComplex.isZero_of_isStrictlyLE J.cochainComplex 0 1 (by decide)
          unfold resolvingHomComponent resolvingHomHorizontal resolvingHomVertical
          rw [δ_v (n : ℤ) ((n : ℤ) + 1) rfl z (-(↑(0 : ℕ) : ℤ)) (↑(p + 1)) (by omega)
            (↑p) 1 (by omega) (by norm_num)]
          have hv : J.cochainComplex.d (-(↑(0 : ℕ) : ℤ)) 1 = 0 := hz.eq_of_tgt _ _
          rw [hv, zero_comp, smul_zero, add_zero, I.cochainComplex_d _ _ p (p + 1) rfl rfl]
          simp only [resolvingHomHorizontal, resolvingHomVertical, resolvingHomComponent,
            Category.assoc, Nat.cast_zero, neg_zero, Iso.inv_hom_id, Category.comp_id, smul_zero, add_zero]
      | succ a =>
          unfold resolvingHomComponent resolvingHomHorizontal resolvingHomVertical
          rw [δ_v (n : ℤ) ((n : ℤ) + 1) rfl z (-(↑(a + 1) : ℤ)) (↑(p + 1)) (by omega)
            (↑p) (-(a : ℤ)) (by omega) (by omega),
            I.cochainComplex_d _ _ p (p + 1) rfl rfl,
            J.cochainComplex_d _ _ (a + 1) a rfl rfl]
          simp only [resolvingHomHorizontal, resolvingHomVertical, resolvingHomComponent,
            Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
            Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
            Nat.cast_succ, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable (n : ℕ)
  (f : J.complex.X n ⟶ Y) (hf : J.complex.d (n + 1) n ≫ f = 0)
  (g : X ⟶ I.cocomplex.X n) (hg : g ≫ I.cocomplex.d n (n + 1) = 0)

local notation "F" => (projectiveResolutionExtCocycle J n f hf).postcomp I.ι'
local notation "G" => (injectiveResolutionExtCocycle I n g hg).precomp J.π'

/-- The augmented projective representative is supported in resolving degree zero. -/
theorem resolvingHomComponent_projective_augmented_zero (p a : ℕ)
    (h : (p : ℤ) + a = n) (hp : p ≠ 0) :
    c (F).1 p a h = 0 := by
  let z := (projectiveResolutionExtCocycle J n f hf).1
  let u := Cochain.ofHom I.ι'
  have hz : IsZero (((CochainComplex.singleFunctor C 0).obj Y).X (p : ℤ)) :=
    HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y p (by exact_mod_cast hp)
  have hdeg : -(a : ℤ) + n = p := by omega
  have hv : z.v (-(a : ℤ)) p hdeg = 0 := hz.eq_of_tgt _ _
  unfold resolvingHomComponent
  change _ ≫ (z.comp u (add_zero (n : ℤ))).v (-(a : ℤ)) p hdeg ≫ _ = 0
  rw [Cochain.comp_zero_cochain_v, hv]
  simp only [zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- In resolving degree zero, the image of the projective representative
is postcomposition with the injective augmentation. -/
theorem resolvingHomComponent_projective_augmented :
    c (F).1 0 n (by simp) = f ≫ I.ι.f 0 := by
  let z := (projectiveResolutionExtCocycle J n f hf).1
  let u := Cochain.ofHom I.ι'
  unfold resolvingHomComponent
  change _ ≫ (z.comp u (add_zero (n : ℤ))).v (-(n : ℤ)) 0 (by omega) ≫ _ = _
  rw [Cochain.comp_zero_cochain_v]
  simp only [z, u, projectiveResolutionExtCocycle, Cocycle.toSingleMk_coe,
    Cochain.toSingleMk_v, Cochain.ofHom_v, I.ι'_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  let e := I.cochainComplexXIso 0 0 (by simp)
  change f ≫ I.ι.f 0 ≫ e.inv ≫ e.hom = f ≫ I.ι.f 0
  rw [e.inv_hom_id, Category.comp_id]

/-- The augmented injective representative is supported in exterior degree zero. -/
theorem resolvingHomComponent_injective_augmented_zero (p a : ℕ)
    (h : (p : ℤ) + a = n) (ha : a ≠ 0) :
    c (G).1 p a h = 0 := by
  let z := (injectiveResolutionExtCocycle I n g hg).1
  let u := Cochain.ofHom J.π'
  have hz : IsZero (((CochainComplex.singleFunctor C 0).obj X).X (-(a : ℤ))) :=
    HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (-(a : ℤ)) (by omega)
  have hdeg : -(a : ℤ) + n = p := by omega
  have hv : z.v (-(a : ℤ)) p hdeg = 0 := hz.eq_of_src _ _
  unfold resolvingHomComponent
  change _ ≫ (u.comp z (zero_add (n : ℤ))).v (-(a : ℤ)) p hdeg ≫ _ = 0
  rw [Cochain.zero_cochain_comp_v, hv]
  simp only [zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- In exterior degree zero, the image of the injective representative
is precomposition with the projective augmentation. -/
theorem resolvingHomComponent_injective_augmented :
    c (G).1 n 0 (by simp) = J.π.f 0 ≫ g := by
  let z := (injectiveResolutionExtCocycle I n g hg).1
  let u := Cochain.ofHom J.π'
  unfold resolvingHomComponent
  change _ ≫ (u.comp z (zero_add (n : ℤ))).v 0 (n : ℤ) (zero_add _) ≫ _ = _
  rw [Cochain.zero_cochain_comp_v]
  simp only [z, u, injectiveResolutionExtCocycle, Cocycle.fromSingleMk_coe,
    Cochain.fromSingleMk_v, Cochain.ofHom_v, J.π'_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  let e := J.cochainComplexXIso 0 0 (by simp)
  change e.inv ≫ e.hom ≫ J.π.f 0 ≫ g = J.π.f 0 ≫ g
  rw [e.inv_hom_id_assoc]

end NativeResolutionComponents

/-- Reindex horizontal and vertical contributions from one finite
diagonal to the next, with zero at the two missing predecessors. -/
theorem sum_resolvingDiagonal_differential
    {V : Type*} [AddCommMonoid V] (n : ℕ)
    (horizontal vertical : ℕ × ℕ → V)
    (hh : horizontal (0, n + 1) = 0) (hv : vertical (n + 1, 0) = 0) :
    (∑ q ∈ Finset.antidiagonal (n + 1), (horizontal q + vertical q)) =
      ∑ q ∈ Finset.antidiagonal n,
        (horizontal (q.1 + 1, q.2) + vertical (q.1, q.2 + 1)) := by
  rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := horizontal),
    Finset.Nat.sum_antidiagonal_succ' (f := vertical), hh, hv, zero_add, zero_add,
    Finset.sum_add_distrib]

end ClassicalFPP
