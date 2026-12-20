import ClassicalFPP.ProjectiveSequenceExtConnecting
import ClassicalFPP.ResolutionCochainSigns

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {X X' Y : C}

/-- The actual extended projective Hom cochain respects every prescribed
morphism of projective resolutions. -/
theorem projectiveResolutionExtCochain_precomp
    {R : ProjectiveResolution X} {R' : ProjectiveResolution X'}
    {a : X ⟶ X'} (r : ProjectiveResolution.Hom R R' a)
    (n : ℕ) (f : R'.complex.X n ⟶ Y) :
    projectiveResolutionExtCochain R n (r.hom.f n ≫ f) =
      (Cochain.ofHom r.hom').comp (projectiveResolutionExtCochain R' n f) (zero_add _) := by
  unfold projectiveResolutionExtCochain
  rw [← Cochain.toSingleMk_precomp]
  congr 1
  rw [r.hom'_f (-(n : ℤ)) n rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable [HasExt.{v} C]

/-- For a short exact sequence of actual projective resolutions, the
ordinary quotient cycle represents native first-variable Ext composition.
The two integer Hom differential signs cancel. -/
theorem projectiveSequence_extClass_comp
    (S : ShortComplex C) (hS : S.ShortExact)
    (R₁ : ProjectiveResolution S.X₁) (R₂ : ProjectiveResolution S.X₂)
    (R₃ : ProjectiveResolution S.X₃)
    (a : ProjectiveResolution.Hom R₁ R₂ S.f)
    (b : ProjectiveResolution.Hom R₂ R₃ S.g)
    (hzero : a.hom ≫ b.hom = 0)
    (hR : (ShortComplex.mk a.hom b.hom hzero).ShortExact)
    (n : ℕ)
    (z : R₁.complex.X n ⟶ Y) (hz : R₁.complex.d (n + 1) n ≫ z = 0)
    (y : R₂.complex.X n ⟶ Y) (hy : a.hom.f n ≫ y = z)
    (x : R₃.complex.X (n + 1) ⟶ Y)
    (hx : R₃.complex.d (n + 2) (n + 1) ≫ x = 0)
    (hxy : b.hom.f (n + 1) ≫ x = R₂.complex.d (n + 1) n ≫ y) :
    R₃.extMk x (n + 2) rfl hx =
      hS.extClass.comp (R₁.extMk z (n + 1) rfl hz) (by omega) := by
  let z' := projectiveResolutionExtCocycle R₁ n z hz
  let x' := projectiveResolutionExtCocycle R₃ (n + 1) x hx
  have ha : (Cochain.ofHom a.hom').comp
      (projectiveResolutionExtCochain R₂ n y) (zero_add _) = z'.1 := by
    rw [← projectiveResolutionExtCochain_precomp, hy]
    rfl
  have hb : (Cochain.ofHom b.hom').comp
      (((n + 1 : ℕ) : ℤ).negOnePow • x').1 (zero_add _) =
        δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (projectiveResolutionExtCochain R₂ n y) := by
    change (Cochain.ofHom b.hom').comp
      (((n + 1 : ℕ) : ℤ).negOnePow • projectiveResolutionExtCochain R₃ (n + 1) x)
        (zero_add _) = _
    rw [Cochain.comp_units_smul, ← projectiveResolutionExtCochain_precomp, hxy,
      projectiveResolutionExtCochain_δ]
  have h := projectiveSequence_extClass_comp_of_cochains S hS R₁ R₂ R₃ a b hzero hR n
    z' (projectiveResolutionExtCochain R₂ n y) (((n + 1 : ℕ) : ℤ).negOnePow • x') ha hb
  let F := R₃.extAddEquivCohomologyClass.symm.toAddMonoidHom.comp
    (CohomologyClass.mkAddMonoidHom R₃.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) ((n + 1 : ℕ) : ℤ))
  change F (((n + 1 : ℕ) : ℤ).negOnePow • x') =
    ((n + 1 : ℕ) : ℤ).negOnePow •
      hS.extClass.comp (R₁.extMk z (n + 1) rfl hz) (by omega) at h
  rw [map_zsmul_unit] at h
  have hs := congrArg (fun e ↦ ((n + 1 : ℕ) : ℤ).negOnePow • e) h
  simp only [smul_smul, Int.units_mul_self, one_smul] at hs
  have hF : F x' = R₃.extMk x (n + 2) rfl hx := by rfl
  exact hF.symm.trans hs

end ClassicalFPP

