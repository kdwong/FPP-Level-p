import ClassicalFPP.SectionSevenOpposition
import ClassicalFPP.SectionSevenFamily

/-! Persistence of Hermiticity for the genuine spin families. -/

noncomputable section
open Representation Module CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra
variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Group K] [TopologicalSpace K]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates} {δ : CompactType A}

namespace Family

variable (F : Family P κ S J δ)

local notation "γ" => P.pairCoordinatesConjugation F.real

/-- Existence of a nondegenerate invariant Hermitian form on the
selected module at the indicated parameter. -/
def Hermitian (t : Ray) : Prop :=
  ∃ H : (J t).InvariantHermitianForm (γ), H.toForm.Nondegenerate

theorem forms (ht : ∀ t, TwistInvariant (J t) (complexificationLieEquiv P.theta)) :
    ∀ t, F.Hermitian t := by
  exact fun t ↦ (F.criterion t).mp (ht t)

theorem inner_forms (h : Inner P) : ∀ t, F.Hermitian t :=
  F.forms fun t ↦ h.twist (fun a b he ↦ F.separates a b fun k ↦ he (κ k).ofConv) (J t)

variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}

/-- For a non-inner minimal factor use the fixed odd split face.
The initial form is needed only in the split case. -/
def LineSymmetry (d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop :=
  Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧ F.Hermitian origin ∧ Nonempty (SplitData x I P κ S J δ))

theorem line_forms (M : LineMotion d x I)
    (hm : finrank ℂ ((typeAt κ δ).IntertwiningMap (compactAt κ (S origin))) = 1)
    (h : F.LineSymmetry d x I) : ∀ t, F.Hermitian t := by
  rcases h with h | ⟨rfl, hc, ⟨H, hH⟩, ⟨T⟩⟩
  · exact F.inner_forms h
  have ht := (F.criterion origin).mpr ⟨H, hH⟩
  exact F.forms (T.twist M hc hm ht)

end Family
end ClassicalFPP.SectionSeven
