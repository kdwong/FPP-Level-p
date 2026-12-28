import ClassicalFPP.ZuckermanCocycleRepresentatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor zuckermanDerivedHomIso

universe u
variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (T : Representations.{u} P) [Projective T]
  (V : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution V) (n : ℕ)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (op T)
local notation "F₀" => Functor.obj (linearCoyoneda ℂ _) (op (Functor.obj (Res) T))
local notation "η" => zuckermanHomIso r hP T
local notation "adj" => restrictCompactZuckermanAdjunction r hP
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) I.cocomplex
local notation "N" => Functor.obj (Functor.mapHomologicalComplex (F₀) (ComplexShape.up ℕ)) I.cocomplex
local notation "M" => Functor.obj (Functor.mapHomologicalComplex (F) (ComplexShape.up ℕ)) (K)
local notation "E" => Iso.app (Functor.mapHomologicalComplexCompIso (η) (ComplexShape.up ℕ)) I.cocomplex
local notation "res" => InjectiveResolution.isoRightDerivedObj I (Γ) n
local notation "e" => zuckermanDerivedHomIso hP hQ r T V I n

set_option maxHeartbeats 600000 in
/-- A prescribed restricted injective cocycle lifts to an actual Zuckerman
cocycle with exactly the prescribed counit, representing the inverse of
the existing derived Hom comparison. -/
theorem exists_zuckermanDerivedHomIso_inverse_cocycle (α : (N).cycles n) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ β : T ⟶ (K).cycles n,
      β ≫ (K).homologyπ n = ((e).inv ((N).homologyπ n α)) ≫ (res).hom ∧
      (Res).map (β ≫ (K).iCycles n) ≫ (adj).counit.app (I.cocomplex.X n) =
        (N).iCycles n α := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let θ := HomologicalComplex.cyclesMap (E).inv n α
  let β := (((K).sc n).mapCyclesIso (F)).hom θ
  have hβ : β ≫ (K).iCycles n = (M).iCycles n θ := by
    have h := congrArg (fun f ↦ f θ) (ShortComplex.mapCyclesIso_hom_iCycles ((K).sc n) (F))
    convert h using 1 <;> rfl
  have hθ : (M).iCycles n θ = (E).inv.f n ((N).iCycles n α) :=
    congrArg (fun f ↦ f α) (HomologicalComplex.cyclesMap_i (E).inv n)
  have hE : (E).hom.f n ((E).inv.f n ((N).iCycles n α)) = (N).iCycles n α :=
    congrArg (fun f ↦ f ((N).iCycles n α)) (HomologicalComplex.congr_hom (E).inv_hom_id n)
  have hc : (Res).map (β ≫ (K).iCycles n) ≫ (adj).counit.app (I.cocomplex.X n) =
      (N).iCycles n α := by
    calc
      _ = (η).hom.app (I.cocomplex.X n) (β ≫ (K).iCycles n) :=
        (zuckermanHomIso_hom_apply r hP T _ _).symm
      _ = (η).hom.app (I.cocomplex.X n) ((E).inv.f n ((N).iCycles n α)) :=
        congrArg ((η).hom.app (I.cocomplex.X n)) (hβ.trans hθ)
      _ = _ := by convert hE using 1 <;> rfl
  let f := β ≫ (K).homologyπ n ≫ (res).inv
  have hlift : β ≫ (K).homologyπ n = f ≫ (res).hom := by
    dsimp only [f]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨α', hα', hc'⟩ := exists_zuckermanDerivedHomIso_cocycle r hP hQ T V I n f β hlift
  have ha : α' = α :=
    (ModuleCat.mono_iff_injective ((N).iCycles n)).mp inferInstance (hc'.trans hc)
  rw [ha] at hα'
  have hf : f = (e).inv ((N).homologyπ n α) :=
    (congrArg (fun g ↦ g f) (e).hom_inv_id).symm.trans (congrArg (e).inv hα')
  exact ⟨β, hlift.trans (congrArg (· ≫ (res).hom) hf), hc⟩

end ClassicalFPP.Representations
