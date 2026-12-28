import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.HomologyComparisonCycles

noncomputable section

open CategoryTheory Opposite

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (T : Representations.{u} P)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (op T)
local notation "F₀" => Functor.obj (linearCoyoneda ℂ _) (op (Functor.obj (Res) T))
local notation "η" => zuckermanHomIso r hP T
local notation "adj" => restrictCompactZuckermanAdjunction r hP

/-- The actual Zuckerman Hom comparison is restriction followed by the
actual adjunction counit. -/
theorem zuckermanHomIso_hom_apply (V : Representations.{u} Q) (f : T ⟶ (Γ).obj V) :
    (η).hom.app V f = (Res).map f ≫ (adj).counit.app V := by
  change ((adj).homEquiv T V).symm f = _
  rw [Adjunction.homEquiv_counit]

variable [Projective T] (V : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution V) (n : ℕ)

local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) I.cocomplex
local notation "N" => Functor.obj (Functor.mapHomologicalComplex (F₀) (ComplexShape.up ℕ)) I.cocomplex
local notation "E" => Iso.app (Functor.mapHomologicalComplexCompIso (η) (ComplexShape.up ℕ)) I.cocomplex
local notation "res" => InjectiveResolution.isoRightDerivedObj I (Γ) n
local notation "e" => zuckermanDerivedHomIso hP hQ r T V I n

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an equivariant cocycle lift, the actual derived multiplicity map is
represented by restriction followed by the termwise Zuckerman counit. -/
theorem exists_zuckermanDerivedHomIso_cocycle
    (f : T ⟶ ((RΓ) n).obj V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∀ (β : T ⟶ (K).cycles n), β ≫ (K).homologyπ n = f ≫ (res).hom →
      ∃ α : (N).cycles n,
        (e).hom f = (N).homologyπ n α ∧
        (N).iCycles n α = (Res).map (β ≫ (K).iCycles n) ≫ (adj).counit.app (I.cocomplex.X n) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  intro β hβ
  let q := (((K).sc n).mapCyclesIso (F)).inv
  let α := HomologicalComplex.cyclesMap (E).hom n (q β)
  refine ⟨α, ?_, ?_⟩
  · have h := congrArg (fun t ↦ t β) (homologyComparisonIso_cycles I.cocomplex n (res) (η))
    change (homologyComparisonIso I.cocomplex n (res) (η)).hom (β ≫ (K).homologyπ n ≫ (res).inv) = (N).homologyπ n α at h
    have hc : β ≫ (K).homologyπ n ≫ (res).inv = f := by
      rw [← Category.assoc, hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hc] at h
    exact h
  · have hi : q ≫ (((F).mapHomologicalComplex (ComplexShape.up ℕ)).obj (K)).iCycles n =
        (F).map ((K).iCycles n) := by
      have h : (((K).sc n).mapCyclesIso (F)).inv ≫ (((K).sc n).map (F)).iCycles =
          (F).map (((K).sc n).iCycles) := by
        rw [← ShortComplex.mapCyclesIso_hom_iCycles ((K).sc n) (F)]
        exact Iso.inv_hom_id_assoc _ _
      convert h using 1 <;> rfl
    have he := congrArg (fun t ↦ t (q β)) (HomologicalComplex.cyclesMap_i (E).hom n)
    have hq := congrArg (fun t ↦ t β) hi
    have hc : (N).iCycles n α = (η).hom.app (I.cocomplex.X n) (β ≫ (K).iCycles n) := by
      convert he.trans (congrArg ((E).hom.f n) hq) using 1 <;> rfl
    exact hc.trans (zuckermanHomIso_hom_apply r hP T _ _)

end ClassicalFPP.Representations
