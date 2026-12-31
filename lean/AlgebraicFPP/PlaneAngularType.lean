import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualFactors
import AlgebraicFPP.PlaneTrialFromRows
import AlgebraicFPP.PlaneBothEntries

/-! Construction of the target angular type on the original compact group. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)



local notation "R" => CompactRowIndex (Fin 1) (Fin b)


open SpinClifford RationalComodule

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  {σ : CompactType A} {ψ : Dual ℂ D.h}


local notation "L" => CompactRowIndex (Fin 0) (Fin r)
open TwoRows

open CompactPlane SplitMatrices
variable [NeZero b] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
include C in
theorem angular_type (G : PlaneCoordinates D (e))
    (l : Fin r → ℕ) (j : Fin r) (hσ : D.IsHighestWeight σ ψ)
    (ha : ∀ i, 2 * ψ (signedAxes (e) o (.inl i)) = topValue (increment l j) i)
    (hb : ∀ i, ψ (signedAxes (e) o (.inr i)) = 1/2)
    (F : SplitMatrices P r (J)) (hf : F.L = (mat)) :
    ∃ T : Trial F (pairedRows fit o) σ.action l j Complex.I,
      Fintype.card T.I + 1 = 2*b+2 := by
  obtain ⟨N,hn⟩ := even_turns P hθ
  obtain ⟨K,hk⟩ := odd_turns P hθ
  obtain ⟨U⟩ := actual_factors o P hθ D hD C N K hn hk G (increment l j) hσ ha hb fit
  let R₀ := pairedRows fit o
  let Z : Fin r → P.k := fun i ↦ N (pairedTop o (i,false)) (pairedTop o (i,true))
  have he (i : Fin r) : F.L (Z i).val = skewUnit (R₀.u (i,true)) (R₀.u (i,false)) := by
    rw [hf]; exact hn _ _
  have ht (a c : R) (_ : a ≠ c) :
      F.L (K a c).val = skewUnit (oddEntry r b c) (oddEntry r b a) := by
    rw [hf]; exact hk _ _
  refine ⟨trialFromRows F R₀ (τ := σ.action) (l := l) (j := j) U
    (oddEntry r b) (pairedBottom fit o) (fun _ ↦ rfl) (fun _ _ ↦ by simp [R₀,pairedRows,oddEntry])
    he ht,?_⟩
  change Fintype.card R + 1 = 2*b+2
  simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
  omega

#print axioms angular_type
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
