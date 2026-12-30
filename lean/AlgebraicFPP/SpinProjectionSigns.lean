import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.SpinOrdinaryOnLowest
import AlgebraicFPP.SelectionAtProjection
import AlgebraicFPP.OrientedProjectedContents

/-! The genuine first-level signature at the projected parameter of one lowest type. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

open SectionFour CompactFactor

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P

/-- The ordinary inducing modules are specified on the whole group at
zero content and on the zero summand of the projected Levi otherwise. -/
def SpinProjectionSigns (α : Weight a) (β : Weight b)
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (Λ : Q.C.DominantRealParameter) : Prop :=
  if ∀ i, contents α β ε δ i = 0 then
    WholeSeries (e₀) X μ α β ε δ (fun i ↦ ((e₁).repr Λ.val.val i).re)
  else
    ∀ ψ, C.SelectedAtProjection X (T₀) μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (fun i ↦ contents α β ε δ (.inl i))) ψ →
      ResidualInductions (e₀) X μ (T₀) α β ε δ (fun i ↦ ((e₁).repr ψ i).re)

include order hδ hpos hX hlow in
theorem indefinite_of_spin_projection
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hdom : (¬ ∀ i, contents α β ε δ i = 0) →
      C.Dominant (fun _ ↦ True) (spinRows (e₀) α β + (2 : ℂ) • D.rho))
    (ho : SpinProjectionSigns P hθ D Q C hD s α β X μ Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have rule := signed_spinVectorRule P hθ D hD s (order.trans hδ) hδ hpos C.ambientPoints C.ambientConnected
  have hr : RealRows (e₀) := s.real (signature_real_rows P hθ D hD)
  unfold SpinProjectionSigns at ho
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · rw [if_pos hz] at ho
    exact apply_whole (e := e₀) (X := X) (h23 := T₀) hr rule hα hβ hμ hlow H hH
      (ho.minimal C (T₀) (order.trans hδ) hδ hα hβ hz
        (oriented_shifted_chamber P hθ D hD C s hpos))
      (oriented_whole_motion P hθ D Q C hD s (order.trans hδ) hδ hα hβ hX H hH Λ hχ hz hout)
  rw [if_neg hz] at ho
  obtain ⟨y,hy,hny,hg⟩ := spin_content_parabolic P hθ D Q C hD s
    (order.trans hδ) hδ hpos hα hβ (hdom hz) hz
  let Q' := C.projectedParameterParabolic y hy hny
  let T := C.atWeight y hy hny
  let I := orientedSpinInput P hθ D Q' T hD s (order.trans hδ) hδ hpos hα hβ
    (hdom hz) hg X μ hX hlow hμ
  have hs := ho _ (C.selectedAtProjection_of_grading (T₀) y hy hny I)
  have hf := spin_factors_of_inputs P hθ D Q' T hD s I (T₀)
    K hp hu Λ hχ (order.trans hδ) hδ hα hβ hpos (μ := μ) rfl ⟨H,hH⟩ rfl hg
  obtain ⟨hm,he⟩ := ResidualSeries.inductions T hα hβ (order.trans hδ) hδ (hf.residual_iff.mpr hs)
  exact apply_selected (e := e₀) (X := X) (h23 := T₀) hr rule hα hβ hμ hlow H hH
    order hδ hf.positive hm he (oriented_selected_constraints P hθ D Q' T hD s I (T₀)
      (order.trans hδ) hδ hα hβ hg H hH Λ hχ hgood hno hout)

end ClassicalFPP.SectionSeven
