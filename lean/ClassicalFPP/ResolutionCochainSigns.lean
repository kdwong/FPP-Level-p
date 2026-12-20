import ClassicalFPP.HomExtCocycleComparison
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- The extended projective cochain of an arbitrary resolution morphism,
without a closedness hypothesis. -/
def projectiveResolutionExtCochain (R : ProjectiveResolution X) (n : ℕ)
    (f : R.complex.X n ⟶ Y) :
    Cochain R.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  Cochain.toSingleMk ((R.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f) (by omega)

/-- The integer Hom differential on the actual extended projective resolution
has its prescribed degree sign. -/
theorem projectiveResolutionExtCochain_δ (R : ProjectiveResolution X) (n : ℕ)
    (f : R.complex.X n ⟶ Y) :
    δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (projectiveResolutionExtCochain R n f) =
      ((n + 1 : ℕ) : ℤ).negOnePow •
        projectiveResolutionExtCochain R (n + 1) (R.complex.d (n + 1) n ≫ f) := by
  simp only [projectiveResolutionExtCochain]
  rw [Cochain.δ_toSingleMk _ _ ((n + 1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℤ)) (by omega)]
  rw [R.cochainComplex_d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (n + 1) n rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The nonclosed cochain construction extends the existing native projective cocycle. -/
theorem projectiveResolutionExtCocycle_coe (R : ProjectiveResolution X) (n : ℕ)
    (f : R.complex.X n ⟶ Y) (hf : R.complex.d (n + 1) n ≫ f = 0) :
    (projectiveResolutionExtCocycle R n f hf :
      Cochain R.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) =
        projectiveResolutionExtCochain R n f := rfl

/-- The extended injective cochain of an arbitrary resolution morphism. -/
def injectiveResolutionExtCochain (I : InjectiveResolution Y) (n : ℕ)
    (g : X ⟶ I.cocomplex.X n) :
    Cochain ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) :=
  Cochain.fromSingleMk (g ≫ (I.cochainComplexXIso n n rfl).inv) (zero_add _)

/-- For an actual extended injective resolution, the integer Hom differential
is postcomposition by the original resolution differential. -/
theorem injectiveResolutionExtCochain_δ (I : InjectiveResolution Y) (n : ℕ)
    (g : X ⟶ I.cocomplex.X n) :
    δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (injectiveResolutionExtCochain I n g) =
      injectiveResolutionExtCochain I (n + 1) (g ≫ I.cocomplex.d n (n + 1)) := by
  simp only [injectiveResolutionExtCochain]
  rw [Cochain.δ_fromSingleMk _ _ ((n + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) (zero_add _)]
  rw [I.cochainComplex_d (n : ℤ) ((n + 1 : ℕ) : ℤ) n (n + 1) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The nonclosed cochain construction extends the existing native injective cocycle. -/
theorem injectiveResolutionExtCocycle_coe (I : InjectiveResolution Y) (n : ℕ)
    (g : X ⟶ I.cocomplex.X n) (hg : g ≫ I.cocomplex.d n (n + 1) = 0) :
    (injectiveResolutionExtCocycle I n g hg :
      Cochain ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) =
        injectiveResolutionExtCochain I n g := rfl

/-- The last cocycle of the standard cone triangle gives minus the first
component of the actual cone lift. -/
theorem mappingCone_liftCocycle_comp_negative_fst
    {K F G : CochainComplex C ℤ} (φ : F ⟶ G) {n m : ℤ}
    (α : Cocycle K F m) (β : Cochain K G n) (h : n + 1 = m)
    (he : δ n m β + α.1.comp (Cochain.ofHom φ) (add_zero m) = 0) :
    (CochainComplex.mappingCone.liftCocycle φ α β h he).1.comp
        (-(CochainComplex.mappingCone.fst φ).1) h = -α.1 := by
  change (CochainComplex.mappingCone.liftCochain φ α.1 β h).comp
    (-(CochainComplex.mappingCone.fst φ).1) h = -α.1
  rw [Cochain.comp_neg, CochainComplex.mappingCone.liftCochain_fst]

end ClassicalFPP
