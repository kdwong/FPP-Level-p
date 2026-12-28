import ClassicalFPP.PairHermitianFormDescent
import ClassicalFPP.PairKernels
import ClassicalFPP.HarishChandraSubquotients
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {γ : PairConjugation P}
  {S Y : Representations.{u} P}

/-- A nonzero invariant Hermitian form on an irreducible algebraic pair
module is nondegenerate. -/
theorem nondegenerate_of_irreducible_pair (hA : AlgebraicPointsSeparate A)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (hY : Y.IsIrreducible)
    (H : Y.InvariantHermitianForm γ) (hH : H.toForm ≠ 0) :
    H.toForm.Nondegenerate := by
  let f := H.toDualMorphism hA hP
  have hf : f ≠ 0 := by
    intro hz
    apply hH
    ext v w
    rw [← H.toDualMorphism_evaluation hA hP v w]
    change restrictedHermitianEvaluation Y γ hA hP (linearMap f w) v = 0
    simp only [hz, linearMap_zero, LinearMap.zero_apply, map_zero]
  letI := Y.coaction
  let K := linearKernel f
  have hright : H.toForm.SeparatingRight := by
    intro v hv
    have hz : linearMap f v = 0 := by
      apply restrictedHermitianEvaluation_injective Y γ hA hP
      ext w
      rw [map_zero, LinearMap.zero_apply]
      exact (H.toDualMorphism_evaluation hA hP w v).trans (hv w)
    rcases hY.2 K.carrier K.stable with hb | ht
    · have hmem : v ∈ K.carrier := hz
      simpa only [hb, TauCeti.Subcomodule.mem_bot] using hmem
    · exfalso
      apply hf
      apply Representations.hom_ext
      ext w
      have hmem : w ∈ K.carrier := ht ▸ TauCeti.Subcomodule.mem_top w
      exact hmem
  exact ⟨fun v hv ↦ hright v fun w ↦ H.hermitian.eq_iff.mp (hv w), hright⟩

/-- For an irreducible quotient, a nonzero invariant Hermitian form
vanishing on the quotient kernel has that kernel as its radical. -/
theorem kernel_eq_leftRadical_of_irreducible_quotient
    (hA : AlgebraicPointsSeparate A)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (hY : Y.IsIrreducible)
    (H : S.InvariantHermitianForm γ) (hH : H.toForm ≠ 0) (q : S ⟶ Y)
    (hq : Function.Surjective (linearMap q))
    (hvanish : ∀ v : S.V, linearMap q v = 0 → ∀ w : S.V, H.toForm v w = 0) :
    ∀ v : S.V, linearMap q v = 0 ↔ ∀ w : S.V, H.toForm v w = 0 := by
  obtain ⟨Hq, hcomp, _⟩ := H.exists_descendedForm q hq hvanish
  have hHq : Hq.toForm ≠ 0 := by
    intro hz
    apply hH
    ext v w
    simpa only [hz, LinearMap.zero_apply] using (hcomp v w).symm
  have hnd := nondegenerate_of_irreducible_pair hA hP hY Hq hHq
  refine fun v ↦ ⟨hvanish v, fun hv ↦ hnd.1 _ ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := hq y
  exact (hcomp v w).trans (hv w)

/-- Orthogonality to a quotient kernel extends from a set of generators
to its span under the enveloping algebra. -/
theorem vanishes_on_kernel_of_enveloping_generation
    (H : S.InvariantHermitianForm γ) (q : S ⟶ Y) (E : Set S.V)
    (hgen : Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × E ↦
        UniversalEnvelopingAlgebra.lift ℂ S.action d.1 d.2) = ⊤)
    (hE : ∀ v ∈ E, ∀ k : S.V, linearMap q k = 0 → H.toForm k v = 0) :
    ∀ k : S.V, linearMap q k = 0 → ∀ w : S.V, H.toForm k w = 0 := by
  let ρ := UniversalEnvelopingAlgebra.lift ℂ S.action
  let O := fun v : S.V ↦ ∀ k : S.V, linearMap q k = 0 → H.toForm k v = 0
  have hstable (a : UniversalEnvelopingAlgebra ℂ g) (v : S.V) (hv : O v) : O (ρ a v) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» x =>
        intro k hk
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        have hk' : linearMap q (S.action (γ.lie x) k) = 0 := by
          have hq' : linearMap q (S.action (γ.lie x) k) =
              Y.action (γ.lie x) (linearMap q k) := (morphism_intertwines q).1 _ _
          rw [hq', hk, map_zero]
        have h := H.lieInvariant (γ.lie x) k v
        rw [γ.involutive x, map_neg, hv _ hk'] at h
        exact neg_eq_zero.mp h.symm
    | algebraMap c =>
        intro k hk
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          Module.End.one_apply, map_smul, hv k hk, smul_zero]
    | add a b ha hb =>
        intro k hk
        rw [map_add, LinearMap.add_apply, map_add, ha v hv k hk, hb v hv k hk, add_zero]
    | mul a b ha hb =>
        rw [map_mul, Module.End.mul_apply]
        exact ha _ (hb v hv)
  intro k hk w
  have hw : w ∈ Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × E ↦ ρ d.1 d.2) := by
    rw [hgen]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨⟨a, v⟩, rfl⟩ := hw
      exact hstable a v (hE v v.property) k hk
  | zero => exact map_zero _
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, hv, smul_zero]

/-- On the selected source generated by a compact type it suffices to
test orthogonality to the quotient kernel against that type. -/
theorem kernel_eq_leftRadical_of_enveloping_generation
    (hA : AlgebraicPointsSeparate A)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (hY : Y.IsIrreducible)
    (H : S.InvariantHermitianForm γ) (hH : H.toForm ≠ 0) (q : S ⟶ Y)
    (hq : Function.Surjective (linearMap q)) (E : Set S.V)
    (hgen : Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × E ↦
        UniversalEnvelopingAlgebra.lift ℂ S.action d.1 d.2) = ⊤)
    (hE : ∀ v ∈ E, ∀ k : S.V, linearMap q k = 0 → H.toForm k v = 0) :
    ∀ v : S.V, linearMap q v = 0 ↔ ∀ w : S.V, H.toForm v w = 0 :=
  kernel_eq_leftRadical_of_irreducible_quotient hA hP hY H hH q hq
    (vanishes_on_kernel_of_enveloping_generation H q E hgen hE)

end ClassicalFPP.Representations.InvariantHermitianForm
