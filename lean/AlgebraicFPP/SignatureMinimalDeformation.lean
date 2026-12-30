import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.SignatureSpinSymmetry
import AlgebraicFPP.SpinOrdinaryPrincipal
import AlgebraicFPP.OrientedSelection
import AlgebraicFPP.OrientedVectorRule
import AlgebraicFPP.OrientedChamber

/-! The zero-content case of Proposition 7.2. On the original group
only one admissible deformation and its indicated tensor are needed. -/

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
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "L₀" => (fun (zparam : Q.C.DominantRealParameter) ↦
  SectionSeven.lines ((ε + δ) % 2) (contents α β ε δ)
    (fun i ↦ ((e₁).repr zparam.val.val i).re))

include order hδ hpos hlow in
theorem firstLevel_of_single_spin_line
    (R : SpinTorus D (B₀))
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hz : ∀ i, contents α β ε δ i = 0)
    (Λ : Q.C.DominantRealParameter)
    {I : Finset (Fin (zeroSet (contents α β ε δ)).card)}
    (M : LineMotion (L₀ Λ).d (L₀ Λ).x I)
    {allowed : CompactType A₀ → Prop}
    (T : LineTensor (e₀) α β ε δ allowed)
    (L : OrdinaryLineData (P := P) X μ ε δ (L₀ Λ).d (L₀ Λ).x I allowed) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have hr : RealRows (e₀) := s.real (signature_real_rows P hθ D hD)
  have rule := signed_spinVectorRule P hθ D hD s (order.trans hδ) hδ hpos C.ambientPoints C.ambientConnected
  have hs := signature_spin_symmetry P hθ D hD R C.ambientPoints C.ambientConnected hα hβ
    (order.trans hδ) hδ (Q := ε = 1 ∧ δ = 1) (fun he hd ↦ ⟨he,hd⟩)
  have hm : (L₀ Λ).d ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  exact minimal_transfer (e := e₀) (X := X) (h23 := T₀) hr rule hα hβ hμ hlow H hH M
    ((L.principal hm M.nonempty hs T).realization C (T₀) (order.trans hδ) hδ hα hβ hz
      (oriented_shifted_chamber P hθ D hD C s hpos))

include order hδ hpos hX hlow in
theorem firstLevel_spin_zero_content
    (R : SpinTorus D (B₀))
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0) (hout : Λ.OutsideFPP)
    (source : ∀ I, LineMotion (L₀ Λ).d (L₀ Λ).x I → ∃ allowed,
      LineTensor (e₀) α β ε δ allowed ∧
      OrdinaryLineData (P := P) X μ ε δ (L₀ Λ).d (L₀ Λ).x I allowed) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨I,hI⟩ := oriented_whole_motion P hθ D Q C hD s
    (order.trans hδ) hδ hα hβ hX H hH Λ hχ hz hout
  obtain ⟨_,T,L⟩ := source I hI
  exact firstLevel_of_single_spin_line P hθ D Q C hD order hδ hpos hlow s R
    hα hβ hμ H hH hz Λ hI T L

end ClassicalFPP.SectionSeven
