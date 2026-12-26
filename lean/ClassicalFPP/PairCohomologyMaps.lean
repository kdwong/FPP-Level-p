import ClassicalFPP.PairCohomology
import ClassicalFPP.PairCategory
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open CategoryTheory

namespace ClassicalFPP.GKModule.Cochain

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {J J' : Cochain.{u} P}

/-- The morphism of cycles induced by a map of complexes. -/
def mapCycles (f : ∀ n, J.term n ⟶ J'.term n)
    (hf : ∀ n v, J'.d n (linearMap (f n) v) = linearMap (f (n + 1)) (J.d n v))
    (n : ℕ) : (J.cycles n).asGKModule ⟶ (J'.cycles n).asGKModule := by
  let a := (J.cycles n).inclusion
  let c := (J'.cycles n).inclusion
  let m : (J.cycles n).asGKModule.V →ₗ[ℂ] (J'.cycles n).asGKModule.V :=
    ((linearMap (f n)).comp a).codRestrict _ (fun v ↦ by
      change J'.d n (linearMap (f n) (a v)) = 0
      rw [hf, show J.d n (a v) = 0 from v.property, map_zero])
  have hm : c.comp m = (linearMap (f n)).comp a := rfl
  refine ofMap m (intertwines_of_injective_comp (J'.cycles n).inclusion_intertwines
    Subtype.val_injective ?_)
  rw [hm]
  exact intertwines_comp (morphism_intertwines (f n)) (J.cycles n).inclusion_intertwines

@[simp] theorem mapCycles_val (f : ∀ n, J.term n ⟶ J'.term n)
    (hf : ∀ n v, J'.d n (linearMap (f n) v) = linearMap (f (n + 1)) (J.d n v))
    (n : ℕ) (z : (J.cycles n).asGKModule.V) :
    (J'.cycles n).inclusion (linearMap (mapCycles f hf n) z) =
      linearMap (f n) ((J.cycles n).inclusion z) := rfl

private theorem mapCycles_boundary (f : ∀ n, J.term n ⟶ J'.term n)
    (hf : ∀ n v, J'.d n (linearMap (f n) v) = linearMap (f (n + 1)) (J.d n v))
    (n : ℕ) (z : (J.cycles n).asGKModule.V)
    (hz : z ∈ (J.boundariesInCycles n).carrier) :
    linearMap (mapCycles f hf n) z ∈ (J'.boundariesInCycles n).carrier := by
  cases n with
  | zero =>
      letI := (J.cycles 0).asGKModule.coaction
      letI := (J'.cycles 0).asGKModule.coaction
      change z ∈ (⊥ : TauCeti.Subcomodule ℂ A (J.cycles 0).asGKModule.V) at hz
      change linearMap (mapCycles f hf 0) z ∈
        (⊥ : TauCeti.Subcomodule ℂ A (J'.cycles 0).asGKModule.V)
      rw [(TauCeti.Subcomodule.mem_bot.mp hz), map_zero]
      exact TauCeti.Subcomodule.mem_bot.mpr rfl
  | succ n =>
      letI := (J.term n).coaction
      letI := (J'.term n).coaction
      letI := (J.cycles (n + 1)).asGKModule.coaction
      letI := (J'.cycles (n + 1)).asGKModule.coaction
      rw [boundariesInCycles, TauCeti.Comodule.Hom.mem_range] at hz ⊢
      obtain ⟨x, rfl⟩ := hz
      refine ⟨linearMap (f n) x, Subtype.ext ?_⟩
      exact hf n x

/-- The map induced on the actual cocycle quotient. -/
def mapCohomology (f : ∀ n, J.term n ⟶ J'.term n)
    (hf : ∀ n v, J'.d n (linearMap (f n) v) = linearMap (f (n + 1)) (J.d n v))
    (n : ℕ) : J.cohomology n ⟶ J'.cohomology n := by
  letI := (J.cycles n).asGKModule.coaction
  letI := (J'.cycles n).asGKModule.coaction
  let B := J.boundariesInCycles n
  let B' := J'.boundariesInCycles n
  let m := linearMap (mapCycles f hf n)
  let a : (J.cohomology n).V →ₗ[ℂ] (J'.cohomology n).V :=
    B.carrier.toSubmodule.mapQ B'.carrier.toSubmodule m
    (fun z hz ↦ mapCycles_boundary f hf n z hz)
  have ha : a.comp B.projection = B'.projection.comp m := rfl
  refine ofMap a (intertwines_of_comp_surjective B.projection_intertwines
    B.carrier.toSubmodule.mkQ_surjective ?_)
  exact ha.symm ▸ intertwines_comp B'.projection_intertwines
    (morphism_intertwines (mapCycles f hf n))

@[simp] theorem mapCohomology_projection (f : ∀ n, J.term n ⟶ J'.term n)
    (hf : ∀ n v, J'.d n (linearMap (f n) v) = linearMap (f (n + 1)) (J.d n v))
    (n : ℕ) (z : (J.cycles n).asGKModule.V) :
    linearMap (mapCohomology f hf n) ((J.boundariesInCycles n).projection z) =
      (J'.boundariesInCycles n).projection (linearMap (mapCycles f hf n) z) := rfl

/-- A finite-dimensional cochain term has finite-dimensional cohomology. -/
theorem finite_cohomology_of_finite_term (J : Cochain.{u} P) (n : ℕ)
    [Module.Finite ℂ (J.term n).V] : Module.Finite ℂ (J.cohomology n).V := by
  let Z := J.cycles n
  letI := Z.asGKModule.coaction
  let B := J.boundariesInCycles n
  letI : Module.Finite ℂ Z.asGKModule.V :=
    Module.Finite.of_injective Z.inclusion Subtype.val_injective
  exact Module.Finite.of_surjective B.projection B.carrier.toSubmodule.mkQ_surjective

end ClassicalFPP.GKModule.Cochain
