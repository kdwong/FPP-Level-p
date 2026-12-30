import SharedGK.Modules.Basic
import AlgebraicFPP.TraceMultiplicityIndex
import SharedGK.MultiplicitySpaces.MultiplicitySpaces
import AlgebraicFPP.CompactTypeIndex

noncomputable section
open Representation Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionNine
open RationalComodule
open Representation.IntertwiningMap (toLinearMapl)

open ABPTV Langlands.HarishChandra
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
    {Γ : PairConjugation P} {J : HC.{0} R.pair} (K : CompactRealization A)

include K in
/-- For an invariant Hermitian form on a Harish-Chandra module, a
multiplicity form exists and each choice gives exactly the same lower
bounds for the negative index as the trace formula. -/
theorem compact_trace_index
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ) (τ : CompactType A) :
    let E := toLinearMapl (R.action τ.action) J.obj.compactAction
    (∃ m, IsMultiplicityForm E H.toForm m) ∧
      ∀ m, IsMultiplicityForm E H.toForm m → ∀ r,
        NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) r ↔
          r ≤ (inertia m ⊤).2 := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε := K.complexPoints
  have hr (k : K.K) : Γ.coordinate.point (ε k) = ε k := by
    rw [hΓ]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  obtain ⟨p,hp,hi,hpos⟩ :=
    exists_positive_invariant_form_of_compactPoints ε K.regular τ.action
  have hi' := hermitian_at_complexPoints_of_fixedPoints Γ.coordinate τ.action p ε
    K.separating hr hi
  letI := R
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  letI := finite_compact_copies R τ.action J
  obtain ⟨e,he⟩ := exists_copy_equiv R J.obj τ.action
  obtain ⟨m,hm⟩ := exists_multiplicityForm Γ.coordinate R.separates τ.action
    (inCoordinates R J).coaction τ.simple p hp hpos H.toForm hi' H.compactInvariant
  refine ⟨⟨_, hm.reindex (E' := toLinearMapl (R.action τ.action) J.obj.compactAction)
    e he⟩,?_⟩
  exact fun _ h r ↦ negativeIndexAtLeast_iff h r

end ClassicalFPP.SectionNine
