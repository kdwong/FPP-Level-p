import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizedProjection
import AlgebraicFPP.PlaneSeriesAtGrading

/-! The two cases of the cut on a fixed lowest compact type. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 324000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)

variable (s : PlaneSigns a b 0 1)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven CategoryTheory
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}
  {μ : CompactType A₀} {h23 : ABPTV.Theorem23Statement P} {ψ : Dual ℂ Q.C.h}
local notation "ct" => fun i : Fin a ⊕ Fin b ↦ SectionSeven.contents α β 0 1 (.inl i)


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
  (R : Cut α β)
  {v : FullIndex a b 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}

local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD
local notation "entries" => fun i ↦ ((s.fullBasis (c₀)).repr ψ i).re
include K in
theorem series_from_projection
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (sel : C.SelectedAtProjection X h23 μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (ct)) ψ)
    (pr : Parameters R (entries) x) (gap : Exceptional (SectionSeven.contents α β 0 1) (entries) h)
    (hj : Selected R x h j)
    (laws : PlaneInductionTheorems) :
    PlaneSeries (e₀) X μ h23 R x h j := by
  obtain ⟨y,hy,hny,I,ht,hw,ha,he,hg⟩ :=
    normalized_projected_input P hθ D Q C hD s sel gap.positive (.inl (tailIndex R.size j))
  let ev : Dual ℂ Q.C.h → (FullIndex a b 0 1 → ℝ) :=
    fun z i ↦ ((s.fullBasis (c₀)).repr z i).re
  have he' := congrArg ev he
  have pp := (congrArg (fun m ↦ Parameters R m x) he').mpr pr
  have gg := (congrArg (fun m ↦ Exceptional (SectionSeven.contents α β 0 1) m h) he').mpr gap
  exact series_at_grading P hθ D _ (C.atWeight y hy hny) hD s K R (h23 := h23) hp hN T
    hpos hX ho hμ Λ hχ I ht hw ha hg pp gg hj laws

#print axioms series_from_projection
end ClassicalFPP.SectionSix
