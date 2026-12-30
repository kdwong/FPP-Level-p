import AlgebraicFPP.SignatureProjectedImages
import AlgebraicFPP.PositiveOrderRefinement

/-! The ordering and compact tensor in the zero-content case of Lemma 7.1. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

open SectionSeven.Axes
variable {c d : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
open CategoryTheory
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable {μ : CompactType A₀} {X : HC.{0} ρP.pair}

/-- Ordinary induction at regular refinements of the real exponents.
One may choose the orientation of the axes at each refinement. -/
def OrderedSpinImages (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (x : Fin c → ℝ) (I : Finset (Fin c)) (d : ℕ) (α : Weight a) (β : Weight b) : Prop :=
  ∀ y : Fin c → ℝ, (∀ i, 0 < y i) → Function.Injective y →
    (∀ i j, x i < x j → y i < y j) →
    ∃ f : RealFrame Row₁ Row₂ (c+d) c, ∀ allowed,
      LineTensor (e₀) α β ε δ allowed → SpinLinePlanes P hθ f μ allowed →
        ProjectedSpinImages P hθ K hP f y X μ x I allowed

theorem signature_ordered_motion
    (hp : HasSignatureAction P)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hd : d ≤ 1) (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hχ : ∃ T : PositiveCartan (ℂ ⊗[ℝ] g₀),
      T.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    {x : Fin c → ℝ} {I : Finset (Fin c)} (hm : LineMotion d x I)
    (h : OrderedSpinImages P hθ D hD s K hP X μ x I d α β) :
    ∃ allowed, LineTensor (e₀) α β ε δ allowed ∧
      OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  obtain ⟨y,hy,hi,horder⟩ := SectionFour.exists_positive_order_refinement x
  obtain ⟨f,hf⟩ := h y hy hi horder
  have ht : 0 < c := by
    obtain ⟨i,_⟩ := hm.nonempty
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨allowed,T,hframe⟩ := signature_line_planes_in_frame P hθ D hD s
    hp hN hA hc hε hδ hpos hμ ha hb hz ht f
  exact ⟨allowed,T,line_data_of_projected P hθ K hP f y hd hy hi hc hX ho hχ hm horder hframe
    (hf allowed T hframe)⟩

end ClassicalFPP.SectionSix
