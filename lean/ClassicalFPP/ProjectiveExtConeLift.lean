import ClassicalFPP.ResolutionCochainSigns

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- The actual nonclosed projective cochain respects coefficient postcomposition. -/
theorem projectiveResolutionExtCochain_postcomp (P : ProjectiveResolution X)
    (n : ℕ) (f : P.complex.X n ⟶ Y) (a : Y ⟶ Z) :
    projectiveResolutionExtCochain P n (f ≫ a) =
      (projectiveResolutionExtCochain P n f).comp
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map a)) (add_zero _) := by
  simpa only [projectiveResolutionExtCochain, Category.assoc] using
    Cochain.toSingleMk_postcomp
      ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f) (by omega) a

/-- The signed first component and an actual coefficient lift satisfy the
cocycle relation required by the standard cone. -/
theorem projectiveResolution_cone_relation (P : ProjectiveResolution X)
    (S : ShortComplex C) (n : ℕ)
    (x : P.complex.X (n + 1) ⟶ S.X₁)
    (hx : P.complex.d (n + 2) (n + 1) ≫ x = 0)
    (y : P.complex.X n ⟶ S.X₂)
    (hxy : x ≫ S.f = P.complex.d (n + 1) n ≫ y) :
    δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (projectiveResolutionExtCochain P n y) +
      (((n : ℤ).negOnePow • projectiveResolutionExtCocycle P (n + 1) x hx :
          Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj S.X₁) ((n + 1 : ℕ) : ℤ)) :
          Cochain P.cochainComplex ((CochainComplex.singleFunctor C 0).obj S.X₁) ((n + 1 : ℕ) : ℤ)).comp
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)) (add_zero _) = 0 := by
  rw [projectiveResolutionExtCochain_δ, Cocycle.coe_units_smul,
    projectiveResolutionExtCocycle_coe, Cochain.units_smul_comp,
    ← projectiveResolutionExtCochain_postcomp, hxy]
  simp only [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.neg_smul, neg_add_cancel]

/-- The actual cone cocycle attached to a projective cocycle lift. -/
def projectiveResolutionConeCocycle (P : ProjectiveResolution X)
    (S : ShortComplex C) (n : ℕ)
    (x : P.complex.X (n + 1) ⟶ S.X₁)
    (hx : P.complex.d (n + 2) (n + 1) ≫ x = 0)
    (y : P.complex.X n ⟶ S.X₂)
    (hxy : x ≫ S.f = P.complex.d (n + 1) n ≫ y) :
    Cocycle P.cochainComplex
      (CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map S.f)) (n : ℤ) :=
  CochainComplex.mappingCone.liftCocycle _
    ((n : ℤ).negOnePow • projectiveResolutionExtCocycle P (n + 1) x hx)
    (projectiveResolutionExtCochain P n y) (by omega)
    (projectiveResolution_cone_relation P S n x hx y hxy)

end ClassicalFPP
