import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTraceIndex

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
/-- Positivity of the negative index on the compact multiplicity space,
in the notation of Section 2.1. -/
theorem positive_negative_index_iff
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ) (τ : CompactType A) :
    NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) 1 ↔
      ∃ m, IsMultiplicityForm (toLinearMapl (R.action τ.action) J.obj.compactAction) H.toForm m ∧
        0 < (inertia m ⊤).2 := by
  obtain ⟨⟨m,hm⟩,h⟩ := compact_trace_index (P := P) (R := R) (J := J) K hΓ H τ
  exact ⟨fun e ↦ ⟨m,hm,(h m hm 1).mp e⟩, fun ⟨m',hm',e⟩ ↦ (h m' hm' 1).mpr e⟩

end ClassicalFPP.SectionNine
