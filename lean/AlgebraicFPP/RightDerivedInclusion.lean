import ClassicalFPP.RightDerivedShortExact

/-! Injectivity in one degree of the long exact sequence, including degree zero. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace ClassicalFPP.RightDerived

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

omit [EnoughInjectives C] in
private theorem exists_singleTriangle_plus (S : ShortComplex C) (hS : S.ShortExact) :
    let F := Plus.singleFunctor C 0
    ∃ δ, Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang (Plus C) := by
  intro F
  let i : Plus C ⥤ DerivedCategory C := Plus.ι
  let e := i.commShiftIso (1 : ℤ)
  let δ := i.preimage (X := F.obj S.X₃)
    (Y := (shiftFunctor (Plus C) (1 : ℤ)).obj (F.obj S.X₁))
    (hS.singleδ ≫ e.inv.app (F.obj S.X₁))
  let T := Triangle.mk (F.map S.f) (F.map S.g) δ
  refine ⟨δ, (i.map_distinguished_iff T).mp ?_⟩
  refine isomorphic_distinguished hS.singleTriangle hS.singleTriangle_distinguished _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp]
    have hid := (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id ((i.mapTriangle.obj T).obj₁)
    rw [hid, Category.comp_id]
    change i.map δ ≫ e.hom.app (F.obj S.X₁) = hS.singleδ
    dsimp only [δ]
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    let δ₀ : i.obj (F.obj S.X₃) ⟶
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).obj (i.obj (F.obj S.X₁)) := hS.singleδ
    change δ₀ ≫ 𝟙 _ = δ₀
    exact Category.comp_id δ₀

variable (F : C ⥤ D) [F.Additive]

local notation "H" n:arg => DerivedCategory.homologyFunctor D n

/-- The map on the first two terms is monic in degree n when the quotient
has zero cohomology in degree n − 1. At n = 0 the condition is empty. -/
theorem rightDerived_mono_on_shortExact (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (hz : ∀ j : ℕ, j + 1 = n → IsZero ((F.rightDerived j).obj S.X₃)) :
    Mono ((F.rightDerived n).map S.f) := by
  obtain ⟨δ, hδ⟩ := exists_singleTriangle_plus S hS
  let L := totalOnInjectives F ⋙ (Plus.ι : Plus D ⥤ DerivedCategory D)
  let A := Plus.singleFunctor C 0
  let T := L.mapTriangle.obj (Triangle.mk (A.map S.f) (A.map S.g) δ)
  have hd : T ∈ distTriang (DerivedCategory D) := Functor.map_distinguished L _ hδ
  have hm : IsZero ((H ((n : ℤ) - 1)).obj T.obj₃) := by
    change IsZero ((Plus.singleFunctor C 0 ⋙ totalOnInjectives F ⋙
      Plus.homologyFunctor D ((n : ℤ) - 1)).obj S.X₃)
    cases n with
    | zero => exact totalOnInjectives_singleHomology_isZero_of_neg F S.X₃ _ (by simp)
    | succ j =>
      rw [show ((j.succ : ℕ) : ℤ) - 1 = j by simp]
      exact (hz j rfl).of_iso ((totalOnInjectives_singleHomologyNatIso F j).app S.X₃)
  have : Mono ((H (n : ℤ)).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hd ((n : ℤ) - 1) (n : ℤ)
      (by simp)).mpr (hm.eq_of_src _ _)
  let e := totalOnInjectives_singleHomologyNatIso F n
  have he := e.hom.naturality S.f
  change (H (n : ℤ)).map T.mor₁ ≫ e.hom.app S.X₂ =
    e.hom.app S.X₁ ≫ (F.rightDerived n).map S.f at he
  have hm' : Mono (e.inv.app S.X₁ ≫ e.hom.app S.X₁ ≫ (F.rightDerived n).map S.f) := by
    rw [← he]
    infer_instance
  rwa [Iso.inv_hom_id_app_assoc] at hm'

/-- A short exact sequence remains short exact under a given right derived
functor if both adjacent connecting homomorphisms vanish for degree reasons. -/
theorem rightDerived_shortExact_of_adjacent_vanishing
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (h₁ : IsZero ((F.rightDerived (n + 1)).obj S.X₁))
    (h₃ : ∀ j : ℕ, j + 1 = n → IsZero ((F.rightDerived j).obj S.X₃)) :
    (S.map (F.rightDerived n)).ShortExact :=
  ShortComplex.ShortExact.mk' (rightDerived_exact_on_shortExact F S hS n)
    (rightDerived_mono_on_shortExact F S hS n h₃) (rightDerived_epi_on_shortExact F S hS n h₁)

end ClassicalFPP.RightDerived
