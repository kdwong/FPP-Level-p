import ClassicalFPP.ResolutionExt
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Complex.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ClassicalFPP

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [HasExt.{v} C]
  {Y : C} (I : InjectiveResolution Y)

theorem injectiveHomology_isZero_iff_primitives (X : C) (n : ℕ) :
    IsZero ((injectiveExtCochains (R := ℂ) I X).homology (n + 1)) ↔
      ∀ f : X ⟶ I.cocomplex.X (n + 1), f ≫ I.cocomplex.d (n + 1) (n + 2) = 0 →
        ∃ g : X ⟶ I.cocomplex.X n, g ≫ I.cocomplex.d n (n + 1) = f := by
  let K := injectiveExtCochains (R := ℂ) I X
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp)]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change (∀ f, f ≫ I.cocomplex.d (n + 1) (n + 2) = 0 ↔
    ∃ g, g ≫ I.cocomplex.d n (n + 1) = f) ↔ _
  refine ⟨fun h f hf ↦ (h f).mp hf, fun h f ↦ ⟨h f, ?_⟩⟩
  rintro ⟨g, rfl⟩
  rw [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

theorem exists_injective_primitive_of_projectiveDimension
    {X : C} (d n : ℕ) (hn : d < n + 1) (hX : HasProjectiveDimensionLE X d)
    (f : X ⟶ I.cocomplex.X (n + 1)) (hf : f ≫ I.cocomplex.d (n + 1) (n + 2) = 0) :
    ∃ g : X ⟶ I.cocomplex.X n, g ≫ I.cocomplex.d n (n + 1) = f := by
  letI := hX
  letI := HasProjectiveDimensionLT.subsingleton X (d + 1) (n + 1) hn Y
  have hz : IsZero (ModuleCat.of ℂ (Ext X Y (n + 1))) := ModuleCat.isZero_of_subsingleton _
  exact (injectiveHomology_isZero_iff_primitives I X n).mp
    (hz.of_iso (injectiveHomologyIsoExt I X (n + 1))) f hf

/-- A projective resolution supported through degree `d` bounds the
projective dimension by `d`. -/
theorem hasProjectiveDimensionLE_of_resolution {X : C}
    (J : ProjectiveResolution X) (d : ℕ)
    (hJ : ∀ n, d < n → IsZero (J.complex.X n)) :
    HasProjectiveDimensionLE X d := by
  apply HasProjectiveDimensionLT.mk
  intro n hn Z e
  let K := J.complex.linearYonedaObj ℂ Z
  have hterm : IsZero (K.X n) := by
    letI : Subsingleton (K.X n) := ⟨fun f g ↦ (hJ n hn).eq_of_src f g⟩
    exact ModuleCat.isZero_of_subsingleton _
  have hz := (HomologicalComplex.ExactAt.of_isZero hterm).isZero_homology
  exact (ModuleCat.subsingleton_of_isZero (hz.of_iso (projectiveHomologyIsoExt J Z n).symm)).elim e 0

/-- A colimit of a sequence of subobjects has projective dimension at
most the common bound on the initial object and the successive quotients. -/
theorem hasProjectiveDimensionLE_of_sequence [EnoughInjectives C]
    {X : ℕ → C} (i : ∀ a, X a ⟶ X (a + 1)) (hi : ∀ a, Mono (i a))
    (c : Cocone (Functor.ofSequence i)) (hc : IsColimit c)
    (d : ℕ) (h₀ : HasProjectiveDimensionLE (X 0) d)
    (hq : ∀ a, HasProjectiveDimensionLE (cokernel (i a)) d) :
    HasProjectiveDimensionLE c.pt d := by
  apply HasProjectiveDimensionLT.mk
  intro m hm Z e
  cases m with
  | zero => omega
  | succ n =>
    let J := InjectiveResolution.of Z
    let δ := J.cocomplex.d n (n + 1)
    let dNext := J.cocomplex.d (n + 1) (n + 2)
    let j (a : ℕ) : X a ⟶ c.pt := c.ι.app a
    have hj (a : ℕ) : i a ≫ j (a + 1) = j a := by
      have h := c.w (homOfLE (a.le_add_right 1))
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      exact h
    have hz : IsZero ((injectiveExtCochains (R := ℂ) J c.pt).homology (n + 1)) := by
      apply (injectiveHomology_isZero_iff_primitives J c.pt n).mpr
      intro f hf
      let T (a : ℕ) := {b : X a ⟶ J.cocomplex.X n // b ≫ δ = j a ≫ f}
      have hbase : Nonempty (T 0) := by
        have hf₀ : (j 0 ≫ f) ≫ dNext = 0 := by rw [Category.assoc, hf, comp_zero]
        obtain ⟨g, hg⟩ := exists_injective_primitive_of_projectiveDimension J d n hm h₀ (j 0 ≫ f) hf₀
        exact ⟨⟨g, hg⟩⟩
      have step (a : ℕ) (b : T a) : ∃ b' : T (a + 1), i a ≫ b'.val = b.val := by
        letI := hi a
        letI := J.injective n
        let v := Injective.factorThru b.val (i a)
        have hv := Injective.comp_factorThru b.val (i a)
        let z := j (a + 1) ≫ f - v ≫ δ
        have hz₀ : i a ≫ z = 0 := by
          dsimp only [z]
          rw [Preadditive.comp_sub, ← Category.assoc, hj, ← Category.assoc, hv, b.property, sub_self]
        have hzd : z ≫ dNext = 0 := by
          dsimp only [z]
          rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hf,
            show δ ≫ dNext = 0 from J.cocomplex.d_comp_d _ _ _, comp_zero, comp_zero, sub_zero]
        let q := cokernel.π (i a)
        let z₀ := cokernel.desc (i a) z hz₀
        have hqz : q ≫ z₀ = z := cokernel.π_desc _ _ _
        have hz₀d : z₀ ≫ dNext = 0 := (cancel_epi q).mp (by
          rw [← Category.assoc, hqz, hzd, comp_zero])
        obtain ⟨u, hu⟩ := exists_injective_primitive_of_projectiveDimension J d n hm (hq a) z₀ hz₀d
        refine ⟨⟨v + q ≫ u, ?_⟩, ?_⟩
        · rw [Preadditive.add_comp, Category.assoc, hu, hqz]
          dsimp only [z]
          abel
        · rw [Preadditive.comp_add, hv, ← Category.assoc, cokernel.condition, zero_comp, add_zero]
      let b : ∀ a, T a :=
        Nat.rec (motive := T) hbase.some (fun a b₀ ↦ (step a b₀).choose)
      have hb (a : ℕ) : i a ≫ (b (a + 1)).val = (b a).val :=
        (step a (b a)).choose_spec
      let c' : Cocone (Functor.ofSequence i) :=
        ⟨J.cocomplex.X n, NatTrans.ofSequence (fun a ↦ (b a).val) (by
          intro a
          rw [Functor.ofSequence_map_homOfLE_succ]
          change i a ≫ (b (a + 1)).val = (b a).val ≫ 𝟙 (J.cocomplex.X n)
          rw [Category.comp_id]
          exact hb a)⟩
      refine ⟨hc.desc c', hc.hom_ext (fun a ↦ ?_)⟩
      rw [← Category.assoc, hc.fac c' a]
      exact (b a).property
    have he := ModuleCat.subsingleton_of_isZero
      (hz.of_iso (injectiveHomologyIsoExt J c.pt (n + 1)).symm)
    exact he.elim e 0

end ClassicalFPP
