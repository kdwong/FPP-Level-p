import ClassicalFPP.InjectiveExtConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {X X' Y : C}

/-- The actual nonclosed injective cochain respects coefficient precomposition. -/
theorem injectiveResolutionExtCochain_precomp (I : InjectiveResolution Y)
    (n : ℕ) (f : X ⟶ I.cocomplex.X n) (a : X' ⟶ X) :
    injectiveResolutionExtCochain I n (a ≫ f) =
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map a)).comp
        (injectiveResolutionExtCochain I n f) (zero_add _) := by
  simpa only [injectiveResolutionExtCochain, Category.assoc] using
    Cochain.fromSingleMk_precomp a (f ≫ (I.cochainComplexXIso n n rfl).inv) (zero_add _)

variable [HasExt.{v} C]

/-- The native contravariant Ext connecting operation has the prescribed
degree sign on actual injective-resolution representatives. -/
theorem injectiveExt_extClass_comp (I : InjectiveResolution Y)
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (z : S.X₁ ⟶ I.cocomplex.X n) (hz : z ≫ I.cocomplex.d n (n + 1) = 0)
    (y : S.X₂ ⟶ I.cocomplex.X n) (hy : S.f ≫ y = z)
    (x : S.X₃ ⟶ I.cocomplex.X (n + 1))
    (hx : x ≫ I.cocomplex.d (n + 1) (n + 2) = 0)
    (hxy : S.g ≫ x = y ≫ I.cocomplex.d n (n + 1)) :
    I.extMk x (n + 2) rfl hx =
      ((n + 1 : ℕ) : ℤ).negOnePow • hS.extClass.comp (I.extMk z (n + 1) rfl hz) (by omega) := by
  apply injectiveExt_extClass_comp_of_cone I S hS n
    (injectiveResolutionExtCocycle I n z hz)
    (injectiveResolutionExtCochain I n y)
    (injectiveResolutionExtCocycle I (n + 1) x hx)
  · rw [injectiveResolutionExtCocycle_coe, ← injectiveResolutionExtCochain_precomp, hy]
  · rw [injectiveResolutionExtCocycle_coe, ← injectiveResolutionExtCochain_precomp,
      hxy, injectiveResolutionExtCochain_δ]

end ClassicalFPP
