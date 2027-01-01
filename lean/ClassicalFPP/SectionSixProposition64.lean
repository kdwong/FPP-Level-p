import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSixResidualSigns
import ClassicalFPP.SectionSixFactorTransfer
import ClassicalFPP.SectionSixTailTransfer
import ClassicalFPP.SectionSevenCoveredPosition
import SharedGK.Modules.Basic

/-! Proposition 6.4. From the orthogonal deformation to the first noncompact level. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module LieAlgebra ClassicalFPP.SectionFive
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
variable {R : IntegralDatum} {I : Finset (Fin R.f)}

/-- The compact and ordinary induction identifications used for an
individual change of first column. The position of the retained factor
is required only for constituents which actually occur in the selected
module. The two weights in this identification are residual weights. -/
inductive IntegralDatum.Column.Realization (T : R.Column I)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D₀.h)) (X : HC.{0} ρP₀.pair)
    (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) : Prop where
  | mk
    {A g₀ K ι D W : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [Fintype ι] [AddCommGroup D] [Module ℂ D] [AddCommGroup W] [Module ℂ W]
    (P : CartanPair A g₀) [ρP : P.pairCoordinates.Presentation] (S J : Ray → Representations.{0} P.pairCoordinates)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (C : CompactAction κ (P.pairCoordinatesConjugation hP) S)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p)
    (U : CompactType A)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hadm : ∀ t, (J t).IsHarishChandra)
    (hsub : ∀ t, Representations.IsSubquotient (J t) (S t))
    (ho : ∀ t, U.Occurs (J t).coaction)
    (hχ : ∀ t, ∃ D : PositiveCartan (ℂ ⊗[ℝ] g₀), D.HasRealInfinitesimalCharacter (J t).action)
    (ht : ∀ t, TwistInvariant (S t) (complexificationLieEquiv P.theta))
    (τ : ι → CompactType A) (allowed : Set ι)
    (z : ℂ)
    (F : R.HarmonicRestriction z ((typeAt κ U).IntertwiningMap (compactAt κ (S o))) D)
    (ev : ∃ (z' : ℂ) (u : R.AxisWedge), R.HodgeSign z' ∧ u ∈ R.axisFibre z' ∧
      u ≠ 0 ∧ Nonempty (T.Evaluation
      (isotypic (typeAt κ U) (compactAt κ (S o))) C.direction allowed
      (fun i ↦ isotypic (typeAt κ (τ i)) (compactAt κ (S o))) u))
    (ω : Representation ℂ K W)
    (L : ∀ i ∈ allowed, R.ColumnOperator I (typeAt κ (τ i))
      (compactAt κ (S o)) ω (fun t ↦ compactAt κ (J t)))
    (loc : ∀ i ∈ allowed, (τ i).Occurs (J o).coaction →
      ∃ (w : Fin (zeroLength α) → ℤ)
        (w' : Fin (retainedRank β (zeroLength α) ε δ) → ℤ),
        T.Weights (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ) ε δ w w' ∧
        SectionSeven.SpinPosition D₀ X μ (integralRows e α β)
          (signedRows e (extendRow α (SectionFive.zeroLength_le α) w)
            (extendRow β (retained_le β (zeroLength α) ε δ) w') - integralRows e α β)
          h23 (P.pairCoordinatesConjugation hP) (J o) U (τ i))

/-- Proposition 6.4 for the compact realization of the retained
induction. In particular the detecting constituent, both signs on the
selected quotient and the two ambient vector changes are conclusions. -/
theorem proposition64
    (hr : RealRows e) (rule : OrthogonalVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hμ : D₀.IsHighestWeight μ (integralRows e α β))
    (hlow : D₀.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate)
    (hI : R.Admissible I)
    (inductionData : ∃ T : R.Column I, T.Realization e X μ h23 α β ε δ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D₀ X) := by
  obtain ⟨T, hT⟩ := inductionData
  cases hT with
  | mk P S J κ hP h24 C hsep hc hK U hirr hadm hsub ho hχ ht τ allowed z F ev ω L loc =>
    obtain ⟨i, hi, signs⟩ := IntegralDatum.Column.deformation hI hP h24 C hsep hc hK U
      hirr hadm hsub ho hχ ht τ allowed F ev ω L
    have hocc : (τ i).Occurs (J o).coaction := by
      by_contra hn
      obtain ⟨B, x, y, hneg⟩ := signs
      have hy : y.val ∈ (⊥ : Submodule ℂ (J o).V) :=
        (CompactType.isotypic_eq_bot_of_absent _ _ hn).le y.property
      rw [Submodule.mem_bot] at hy
      simp [hy] at hneg
    obtain ⟨w, w', hw, hpos⟩ := loc i hi hocc
    obtain ⟨up, down⟩ := T.extend_neighbors hα hβ hdim hw
    obtain ⟨θ,hθ,hn⟩ := rule α β μ hα hβ hμ _ _ up down
    apply hpos.indefinite H hH hlow (hirr o) ((J o).admissible (hadm o))
      (.mk κ hsep hc (conjugation_fixes_points hP hK)) signs
    · intro B _ _ Q _ C
      rw [add_comm, sub_add_cancel]
      exact compactDominant_of_real_highest C (hr C _ _) hθ
    rw [add_comm, sub_add_cancel]
    exact ⟨θ,hθ,hn⟩

#print axioms proposition64
end ClassicalFPP.SectionSix
