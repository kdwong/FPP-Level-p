import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOpposition
import AlgebraicFPP.AngularInversionSet
import Mathlib.Data.Finset.Lattice.Lemmas

/-! Partial changes of order for any specified second chamber. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (P : GKCoordinates A g) [P.Presentation]
    (r : A →ₐ[ℂ] B) {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ B W) (θ : g ≃ₗ⁅ℂ⁆ g)
    {M : Type} [AddCommGroup M] [Module ℂ M] (v : M →ₗ[ℂ] Dual ℂ C.h)


/-- The hypotheses on the roots are needed only along the part of
the gallery leading to the prescribed second chamber. -/
def Crossable (S : Finset (Pos C)) : Prop :=
  ∀ i ∈ S, (∃ z : M, v z (coroot C i) ≠ 0) ∧
    ∃ R : RootPair C i θ,
      PreservesLine P r (angular R.E R.F) ∧
      ∃ D : Set ℂ, D.Countable ∧
        ∀ X : Representations.{0} P, Weights (X.action (angular R.E R.F)) D

variable {θ}

theorem crossable_of_angular (hg : AngularRoots C P r θ) (hv : Varies C v)
    (S : Finset (Pos C)) : Crossable C P r θ v S :=
  fun i _ ↦ ⟨hv i,hg i⟩

/-- A partial reordering of the roots yields an invertible change
of the evaluation equations outside the exceptional hyperplanes.
The final normalization subtracts exactly the sum of the crossed roots. -/
theorem partial_chamber (S : Finset (Pos C)) (U : C.h)
    (hu : ∀ i, 0 < (signed C S i U).re) (hc : Crossable C P r θ v S) :
    Generic (fun z ↦ Changes (Chamber P r d C.h (v z + C.rho) (positive C C.positiveElement))
      (Chamber P r d C.h (v z + half C S) (positive C U))) := by
  letI : DecidableEq (Pos C) := Classical.decEq _
  obtain ⟨T,ht,hS⟩ := exists_initial_crossings C S U hu
  let f := stage C P r d v
  let t (i : Pos C) := crossing C i T
  have he : Generic (fun z ↦ Changes (f ∅ z) (f (Finset.univ ∩ S) z)) := by
    apply ordered_induction t ht
      (p := fun F ↦ Generic (fun z ↦ Changes (f ∅ z) (f (F ∩ S) z)))
    · rw [Finset.empty_inter]
      exact Generic.all fun _ ↦ Changes.refl _
    intro i ih
    by_cases hi : i ∈ S
    · have hi' : earlier t i ⊆ S := fun j hj ↦ hS i hi j ((earlier_iff t j i).mp hj)
      have he : insert i (earlier t i) ∩ S = insert i (earlier t i) := by
        apply Finset.inter_eq_left.mpr
        exact Finset.insert_subset hi hi'
      have he' : earlier t i ∩ S = earlier t i := Finset.inter_eq_left.mpr hi'
      let goal (B : Finset (Pos C)) := Generic (fun z ↦ Changes (f ∅ z) (f B z))
      have ih' : goal (earlier t i) := (congrArg goal he').mp ih
      obtain ⟨hv,hg⟩ := hc i hi
      have hstage (dec : DecidableEq (Pos C)) :
          Generic (fun z ↦ Changes (f (earlier t i) z)
            (f (@insert (Pos C) (Finset (Pos C)) (@Finset.instInsert (Pos C) dec)
              i (earlier t i)) z)) := by
        have hdec : dec = (fun j k : Pos C ↦ Subtype.instDecidableEq j k) := Subsingleton.elim _ _
        subst dec
        exact adjacent_stage C P r d v T ht i hg hv
      have hchain : goal (insert i (earlier t i)) :=
        (ih'.and (hstage (Classical.decEq _))).mono (fun _ h ↦ h.1.trans h.2)
      exact (congrArg goal he).mpr hchain
    · have he : insert i (earlier t i) ∩ S = earlier t i ∩ S := Finset.insert_inter_of_notMem hi
      exact (congrArg (fun B ↦ Generic (fun z ↦ Changes (f ∅ z) (f B z))) he).mpr ih
  simpa only [Finset.univ_inter, f, stage, nil_empty, half_empty, nil_of_sign C S U hu] using he

end ClassicalFPP.OrdinaryInduction.Angular
