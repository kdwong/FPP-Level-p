import AlgebraicFPP.CompactCartanRoots
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.HCRealPointHermitianPairForm
import ClassicalFPP.CompactTypeHighestComparison
import ClassicalFPP.SectionEightTransfer

/-! Transfer from an exterior-square type on the original group, with
no auxiliary parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  (K : ABPTV.CompactRealization A) (hP : P.AdjointDefinedOverReal)
  [R : P.pairCoordinates.Presentation]

include K in
theorem ABPTV.CompactRealization.real_points :
    SectionFive.CompactRealization (P.pairCoordinatesConjugation hP) := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  exact .mk K.complexPoints K.separating K.regular
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv)

namespace SectionEight
open ABPTV

variable {X : HC.{0} R.pair} {μ τ : CompactType A}
  {η ν : Module.Dual ℂ D.h} {r δ : ℕ} {x : Fin (r+1) → ℝ} {t ε : ℝ}

include K in
/-- The identity on the ambient representation suffices. The isotypic
subspace depends only on the highest weight because the compact group
is connected. -/
theorem PlanePosition.whole (hD : D.HasKillingNorm)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hs : Simple X) (hτ : D.IsHighestWeight τ ν)
    (hc : Nonempty (PlaneComparison R (P.pairCoordinatesConjugation hP) X μ τ x δ t ε)) :
    PlanePosition D X μ η ν x δ t ε := by
  have hsep : SeparatingPointFamily (fun p : A →ₐ[ℝ] ℝ ↦ complexPoint A p) :=
    fun a b he ↦ K.separating a b fun k ↦ he (K.point k).ofConv
  refine .mk (L := R) X μ τ hs (K.real_points hP) ?_ ?_
  · intro _ _
    apply SectionSeven.SpinPosition.ordinary
    refine .whole (LinearEquiv.refl ℂ X.obj.V)
      (fun H ↦ ⟨H.toPairForm X hP hsep,fun _ _ ↦ rfl⟩) (fun _ h ↦ h) ?_
    intro σ hσ
    rw [show η + (ν - η) = ν by abel] at hσ
    exact fun _ h ↦ D.same_highest_isotypic K.algebraicPoints hK
      (D.compact_root_action hD) hτ hσ (inCoordinates R X).coaction h
  intro k hk
  have he : r = k := Nat.succ.inj hk
  subst k
  exact hc

end SectionEight
end ClassicalFPP
