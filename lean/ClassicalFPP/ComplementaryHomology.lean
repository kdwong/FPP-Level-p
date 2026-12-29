import SharedGK.Modules.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Data.Complex.Basic

noncomputable section

open CategoryTheory Category Limits

namespace ClassicalFPP

universe u

variable (K : ChainComplex (ModuleCat.{u} ℂ) ℕ) (L : CochainComplex (ModuleCat.{u} ℂ) ℕ)
  (m : ℕ) (hK : ∀ n, m < n → IsZero (K.X n)) (hL : ∀ n, m < n → IsZero (L.X n))
  (e : ∀ j k, j + k = m → K.X j ≃ₗ[ℂ] L.X k)
  (hd : ∀ j k (h : j + 1 + k = m) (x : K.X (j + 1)),
    e j (k + 1) (by omega) (K.d (j + 1) j x) =
      (-1 : ℂ)^(j + 1) • L.d k (k + 1) (e (j + 1) k h x))

private def complementaryHomologyComparison (j k : ℕ) (h : j + k = m) :
    { a : K.homology j ≅ L.homology k //
      L.homologyπ k ≫ a.inv ≫ K.homologyι j =
        L.iCycles k ≫ (e j k h).symm.toModuleIso.hom ≫ K.pOpcycles j } := by
  let S := K.sc' (j + 1) j (j - 1)
  let T := L.sc' (k - 1) k (k + 1)
  let M : T.X₂ ≅ S.X₂ := (e j k h).symm.toModuleIso
  have fData : ∃ f : T.X₁ ⟶ S.X₁, Epi f ∧ f ≫ S.f = T.f ≫ M.hom := by
    cases k with
    | zero =>
      have hz : IsZero (K.X (j + 1)) := hK _ (by omega)
      refine ⟨0, hz.epi _, ?_⟩
      have hd₀ : L.d 0 0 = 0 := L.shape 0 0 (by decide)
      change (0 : L.X 0 ⟶ K.X (j + 1)) ≫ K.d (j + 1) j =
        L.d 0 0 ≫ (e j 0 h).symm.toModuleIso.hom
      rw [hd₀, zero_comp, zero_comp]
    | succ k =>
      let a : ℂ := (-1)^(j + 1)
      have ha : a ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      let p := e (j + 1) k (by omega)
      let F := p.symm.trans (LinearEquiv.smulOfNeZero ℂ (K.X (j + 1)) a⁻¹ (inv_ne_zero ha))
      refine ⟨F.toModuleIso.hom, (ModuleCat.epi_iff_surjective _).mpr F.surjective, ?_⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change L.X k at x
      change K.d (j + 1) j (a⁻¹ • p.symm x) = (e j (k + 1) h).symm (L.d k (k + 1) x)
      apply (e j (k + 1) h).injective
      rw [map_smul, map_smul, LinearEquiv.apply_symm_apply]
      have hx := hd j k (by omega) (p.symm x)
      change e j (k + 1) h (K.d (j + 1) j (p.symm x)) =
        a • L.d k (k + 1) (p (p.symm x)) at hx
      rw [hx, LinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have gData : ∃ g : T.X₃ ⟶ S.X₃, Mono g ∧ M.hom ≫ S.g = T.g ≫ g := by
    cases j with
    | zero =>
      have hz : IsZero (L.X (k + 1)) := hL _ (by omega)
      refine ⟨0, hz.mono _, ?_⟩
      have hd₀ : K.d 0 0 = 0 := K.shape 0 0 (by decide)
      change (e 0 k h).symm.toModuleIso.hom ≫ K.d 0 0 =
        L.d k (k + 1) ≫ (0 : L.X (k + 1) ⟶ K.X 0)
      rw [hd₀, comp_zero, comp_zero]
    | succ j =>
      let b : ℂ := (-1)^(j + 1)
      have hb : b ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      let p := e j (k + 1) (by omega)
      let G := p.symm.trans (LinearEquiv.smulOfNeZero ℂ (K.X j) b hb)
      refine ⟨G.toModuleIso.hom, (ModuleCat.mono_iff_injective _).mpr G.injective, ?_⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change L.X k at x
      change K.d (j + 1) j ((e (j + 1) k h).symm x) = b • p.symm (L.d k (k + 1) x)
      apply p.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      have hx := hd j k h ((e (j + 1) k h).symm x)
      simpa only [LinearEquiv.apply_symm_apply] using hx
  let φ : T ⟶ S := ⟨fData.choose, M.hom, gData.choose, fData.choose_spec.2, gData.choose_spec.2⟩
  letI : IsIso (ShortComplex.homologyMap φ) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' φ fData.choose_spec.1
      (inferInstanceAs (IsIso M.hom)) gData.choose_spec.1
  have hk₁ : (ComplexShape.down ℕ).prev j = j + 1 :=
    (ComplexShape.down ℕ).prev_eq' rfl
  have hk₃ : (ComplexShape.down ℕ).next j = j - 1 := by
    cases j with
    | zero =>
      apply (ComplexShape.down ℕ).next_eq_self'
      intro n hn
      change n + 1 = 0 at hn
      omega
    | succ n => exact (ComplexShape.down ℕ).next_eq' (show n + 1 = n + 1 from rfl)
  have hl₁ : (ComplexShape.up ℕ).prev k = k - 1 := by
    cases k with
    | zero =>
      apply (ComplexShape.up ℕ).prev_eq_self'
      intro n hn
      change n + 1 = 0 at hn
      omega
    | succ n => exact (ComplexShape.up ℕ).prev_eq' (show n + 1 = n + 1 from rfl)
  have hl₃ : (ComplexShape.up ℕ).next k = k + 1 :=
    (ComplexShape.up ℕ).next_eq' rfl
  let eK := K.homologyIsoSc' _ _ _ hk₁ hk₃
  let eL := L.homologyIsoSc' _ _ _ hl₁ hl₃
  refine ⟨eK ≪≫ (asIso (ShortComplex.homologyMap φ)).symm ≪≫ eL.symm, ?_⟩
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
  change L.homologyπ k ≫ eL.hom ≫ ShortComplex.homologyMap φ ≫ eK.inv ≫ K.homologyι j =
    L.iCycles k ≫ M.hom ≫ K.pOpcycles j
  dsimp only [eK, eL]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    HomologicalComplex.homologyIsoSc'_inv_ι]
  change (L.cyclesIsoSc' _ k _ hl₁ hl₃).hom ≫
    T.homologyπ ≫ ShortComplex.homologyMap φ ≫ S.homologyι ≫
    (K.opcyclesIsoSc' _ j _ hk₁ hk₃).inv = _
  rw [ShortComplex.π_homologyMap_ι_assoc]
  change (L.cyclesIsoSc' _ k _ hl₁ hl₃).hom ≫ T.iCycles ≫
    M.hom ≫ S.pOpcycles ≫ (K.opcyclesIsoSc' _ j _ hk₁ hk₃).inv = _
  rw [HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc,
    HomologicalComplex.pOpcycles_opcyclesIsoSc'_inv]
  rfl

/-- Degreewise complementary isomorphisms with the Chevalley–Eilenberg sign
give isomorphisms on homology, including both endpoints of the degree interval. -/
def complementaryHomologyIso (j k : ℕ) (h : j + k = m) : K.homology j ≅ L.homology k :=
  (complementaryHomologyComparison K L m hK hL e hd j k h).1

/-- On cycles and opcycles the inverse complementary comparison is induced
by the inverse of the complementary term isomorphism. -/
@[reassoc]
theorem complementaryHomologyIso_inv_formula (j k : ℕ) (h : j + k = m) :
    L.homologyπ k ≫ (complementaryHomologyIso K L m hK hL e hd j k h).inv ≫ K.homologyι j =
      L.iCycles k ≫ (e j k h).symm.toModuleIso.hom ≫ K.pOpcycles j :=
  (complementaryHomologyComparison K L m hK hL e hd j k h).2

/-- On cycle representatives, the complementary homology comparison is induced
by the complementary term map, with no additional scalar in the middle term. -/
theorem complementaryHomologyIso_apply_cycle (j k : ℕ) (h : j + k = m)
    (x : K.cycles j) (y : L.cycles k)
    (hxy : e j k h (K.iCycles j x) = L.iCycles k y) :
    (complementaryHomologyIso K L m hK hL e hd j k h).hom (K.homologyπ j x) =
      L.homologyπ k y := by
  let E := complementaryHomologyIso K L m hK hL e hd j k h
  have hi : (e j k h).symm (L.iCycles k y) = K.iCycles j x :=
    (congrArg (e j k h).symm hxy).symm.trans ((e j k h).symm_apply_apply _)
  have hc : E.inv (L.homologyπ k y) = K.homologyπ j x := by
    apply (ModuleCat.mono_iff_injective (K.homologyι j)).mp inferInstance
    have hf := congrArg (fun f : L.cycles k ⟶ K.opcycles j ↦ f y)
      (complementaryHomologyIso_inv_formula K L m hK hL e hd j k h)
    change K.homologyι j (E.inv (L.homologyπ k y)) =
      K.pOpcycles j ((e j k h).symm (L.iCycles k y)) at hf
    exact hf.trans ((congrArg (K.pOpcycles j) hi).trans
      (congrArg (fun f : K.cycles j ⟶ K.opcycles j ↦ f x) (K.homology_π_ι j)).symm)
  calc
    E.hom (K.homologyπ j x) = E.hom (E.inv (L.homologyπ k y)) := congrArg E.hom hc.symm
    _ = L.homologyπ k y := by
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
        congrArg (fun f : L.homology k ⟶ L.homology k ↦ f (L.homologyπ k y)) E.inv_hom_id

/-- A commutative comparison in the complementary terms induces a
commutative comparison on homology. -/
theorem complementaryHomologyIso_inv_naturality
    {K' : ChainComplex (ModuleCat.{u} ℂ) ℕ} {L' : CochainComplex (ModuleCat.{u} ℂ) ℕ}
    (hK' : ∀ n, m < n → IsZero (K'.X n)) (hL' : ∀ n, m < n → IsZero (L'.X n))
    (e' : ∀ j k, j + k = m → K'.X j ≃ₗ[ℂ] L'.X k)
    (hd' : ∀ j k (h : j + 1 + k = m) (x : K'.X (j + 1)),
      e' j (k + 1) (by omega) (K'.d (j + 1) j x) =
        (-1 : ℂ)^(j + 1) • L'.d k (k + 1) (e' (j + 1) k h x))
    (f : K ⟶ K') (g : L ⟶ L') (j k : ℕ) (h : j + k = m)
    (he : (e j k h).symm.toModuleIso.hom ≫ f.f j =
      g.f k ≫ (e' j k h).symm.toModuleIso.hom) :
    (complementaryHomologyIso K L m hK hL e hd j k h).inv ≫
      HomologicalComplex.homologyMap f j =
    HomologicalComplex.homologyMap g k ≫
      (complementaryHomologyIso K' L' m hK' hL' e' hd' j k h).inv := by
  rw [← cancel_epi (L.homologyπ k), ← cancel_mono (K'.homologyι j)]
  simp only [Category.assoc, HomologicalComplex.homologyι_naturality,
    HomologicalComplex.homologyπ_naturality_assoc]
  rw [complementaryHomologyIso_inv_formula_assoc, complementaryHomologyIso_inv_formula]
  simp only [HomologicalComplex.p_opcyclesMap, HomologicalComplex.cyclesMap_i_assoc, reassoc_of% he]

end ClassicalFPP

