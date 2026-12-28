import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.ZuckermanCocycleRepresentatives
import ClassicalFPP.HomExtCocycleComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hfull : Function.Surjective P.inclusion) (hred : RationalComodule.IsLinearlyReductive.{u} A)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (V : Representations.{u} Q)
  (I : CategoryTheory.InjectiveResolution V)
  (J : ProjectiveResolution ((restrictCompactFunctor r).obj T)) (n : ℕ)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) I.cocomplex
local notation "N" => injectiveExtCochains (R := ℂ) I (Functor.obj (Res) T)
local notation "H" => ChainComplex.linearYonedaObj J.complex ℂ V
local notation "res" => InjectiveResolution.isoRightDerivedObj I (Γ)
local notation "proj" => zuckermanCompactHomIsoProjective hP hQ r hfull hred T V I J
local notation "der" => zuckermanDerivedHomIso hP hQ r T V I
local notation "p" => projectiveHomologyIsoExt (R := ℂ) J V
local notation "i" => injectiveHomologyIsoExt (R := ℂ) I (Functor.obj (Res) T)
local notation "adj" => restrictCompactZuckermanAdjunction r hP

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual projective-resolution multiplicity map and the counit cocycle
represent the same Ext class, for every prescribed derived cocycle lift. -/
theorem exists_zuckermanCompactHomIsoProjective_cocycles (f : T ⟶ ((RΓ) n).obj V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    letI : HasExt.{u} (Representations.{u} Q) :=
      @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
    ∀ (β : T ⟶ (K).cycles n), β ≫ (K).homologyπ n = f ≫ (res n).hom →
      ∃ (α : (N).cycles n) (θ : (H).cycles n),
        (proj n).hom f = (H).homologyπ n θ ∧
        (N).iCycles n α = (Res).map (β ≫ (K).iCycles n) ≫ (adj).counit.app (I.cocomplex.X n) ∧
        (p n).hom ((H).homologyπ n θ) = (i n).hom ((N).homologyπ n α) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  letI : Projective T := projective_of_full_compact hfull hred T
  intro β hβ
  obtain ⟨α, hα, hi⟩ := exists_zuckermanDerivedHomIso_cocycle r hP hQ T V I n f β hβ
  obtain ⟨θ, hθ⟩ := (ModuleCat.epi_iff_surjective ((H).homologyπ n)).mp inferInstance ((proj n).hom f)
  refine ⟨α, θ, hθ.symm, hi, ?_⟩
  have hc : (proj n).hom ≫ (p n).hom = (der n).hom ≫ (i n).hom := by
    change (((der n).hom ≫ (i n).hom) ≫ (p n).inv) ≫ (p n).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = (p n).hom ((proj n).hom f) := congrArg (p n).hom hθ
    _ = (i n).hom ((der n).hom f) := congrArg (fun q ↦ q f) hc
    _ = _ := congrArg (i n).hom hα

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In positive degree the actual Zuckerman projective multiplicity image
admits a representative homotopic to its prescribed counit representative. -/
theorem exists_zuckermanCompactHomIsoProjective_homotopy
    (f : T ⟶ ((RΓ) (n + 1)).obj V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    letI : HasExt.{u} (Representations.{u} Q) :=
      @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
    ∀ (β : T ⟶ (K).cycles (n + 1)),
      β ≫ (K).homologyπ (n + 1) = f ≫ (res (n + 1)).hom →
      ∃ (α : (N).cycles (n + 1)) (θ : (H).cycles (n + 1)),
        (proj (n + 1)).hom f = (H).homologyπ (n + 1) θ ∧
        (N).iCycles (n + 1) α = (Res).map (β ≫ (K).iCycles (n + 1)) ≫
          (adj).counit.app (I.cocomplex.X (n + 1)) ∧
        ∃ (hf : J.complex.d (n + 2) (n + 1) ≫ (H).iCycles (n + 1) θ = 0)
          (hg : (N).iCycles (n + 1) α ≫ I.cocomplex.d (n + 1) (n + 2) = 0),
          Nonempty (Homotopy
            ((Cocycle.equivHomShift.symm (projectiveResolutionExtCocycle J (n + 1)
              ((H).iCycles (n + 1) θ) hf)) ≫ I.ι'⟦(n + 1 : ℤ)⟧')
            (J.π' ≫ Cocycle.equivHomShift.symm (injectiveResolutionExtCocycle I (n + 1)
              ((N).iCycles (n + 1) α) hg))) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  letI := HasDerivedCategory.standard (Representations.{u} Q)
  intro β hβ
  obtain ⟨α, θ, hθ, hi, hc⟩ := exists_zuckermanCompactHomIsoProjective_cocycles r hP hQ hfull hred
    T V I J (n + 1) f β hβ
  have hf : J.complex.d (n + 2) (n + 1) ≫ (H).iCycles (n + 1) θ = 0 := by
    have h := congrArg (fun q ↦ q θ) ((H).iCycles_d (n + 1) (n + 2))
    change (H).d (n + 1) (n + 2) ((H).iCycles (n + 1) θ) = 0 at h
    have ht : (H).d (n + 1) (n + 2) ((H).iCycles (n + 1) θ) =
        J.complex.d (n + 2) (n + 1) ≫ (H).iCycles (n + 1) θ := by
      rw [ChainComplex.linearYonedaObj_d]
      rfl
    exact ht.symm.trans h
  have hg : (N).iCycles (n + 1) α ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
    have h := congrArg (fun q ↦ q α) ((N).iCycles_d (n + 1) (n + 2))
    exact h
  exact ⟨α, θ, hθ, hi, hf, hg,
    (homExt_comparison_eq_iff_homotopy_succ J I n θ α _ _ rfl rfl hf hg).mp hc⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In degree zero the actual projective multiplicity representative and
the prescribed counit cocycle factor through the same original morphism. -/
theorem exists_zuckermanCompactHomIsoProjective_zero (f : T ⟶ ((RΓ) 0).obj V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    letI : HasExt.{u} (Representations.{u} Q) :=
      @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
    ∀ (β : T ⟶ (K).cycles 0), β ≫ (K).homologyπ 0 = f ≫ (res 0).hom →
      ∃ (a : (Res).obj T ⟶ V) (θ : (H).cycles 0),
        (proj 0).hom f = (H).homologyπ 0 θ ∧
        (H).iCycles 0 θ = J.π.f 0 ≫ a ∧
        (Res).map (β ≫ (K).iCycles 0) ≫ (adj).counit.app (I.cocomplex.X 0) = a ≫ I.ι.f 0 := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  letI := HasDerivedCategory.standard (Representations.{u} Q)
  intro β hβ
  obtain ⟨α, θ, hθ, hi, hc⟩ := exists_zuckermanCompactHomIsoProjective_cocycles r hP hQ hfull hred
    T V I J 0 f β hβ
  have ha : (N).iCycles 0 α ≫ I.cocomplex.d 0 1 = 0 :=
    congrArg (fun q ↦ q α) ((N).iCycles_d 0 1)
  obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork ((N).iCycles 0 α) ha
  change a ≫ I.ι.f 0 = (N).iCycles 0 α at ha
  have hb : J.complex.d 1 0 ≫ (H).iCycles 0 θ = 0 := by
    have h := congrArg (fun q ↦ q θ) ((H).iCycles_d 0 1)
    change (H).d 0 1 ((H).iCycles 0 θ) = 0 at h
    have ht : (H).d 0 1 ((H).iCycles 0 θ) = J.complex.d 1 0 ≫ (H).iCycles 0 θ := by
      rw [ChainComplex.linearYonedaObj_d]
      rfl
    exact ht.symm.trans h
  obtain ⟨b, hb⟩ := CokernelCofork.IsColimit.desc' J.isColimitCokernelCofork ((H).iCycles 0 θ) hb
  change J.π.f 0 ≫ b = (H).iCycles 0 θ at hb
  have hab : b = a := (homExt_comparison_eq_iff_zero J I θ α b a hb.symm ha.symm).mp hc
  exact ⟨a, θ, hθ, hb.symm.trans (congrArg (J.π.f 0 ≫ ·) hab), hi.symm.trans ha.symm⟩

end ClassicalFPP.Representations
