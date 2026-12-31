import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOddHighest
import AlgebraicFPP.PlaneOddTurns
import AlgebraicFPP.PlaneRestrictedOdd

/-! Action of the odd compact factor on the cyclic span of a highest vector. -/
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

variable [NeZero b] [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  {σ : CompactType A} {ψ : Dual ℂ D.h}

include C in
theorem odd_compact_action (L : PlaneCoordinates D (e))
    (hσ : D.IsHighestWeight σ ψ) (hψ : ψ ((e) (.inr 0)) = 1/2)
    (K : R → R → P.k)
    (hk : ∀ i j, (mat) (K i j).val = skewUnit ((oddEntry r b) j) ((oddEntry r b) i))
    (X : Submodule ℂ (Fin σ.dim → ℂ))
    (hx : ∀ i j, ∀ v ∈ X, P.compactRationalAction σ.action (K i j) v ∈ X) :
    ∃ F : CliffordAlgebra (form R) →ₐ[ℂ] End ℂ X, ∀ i j, i ≠ j →
      ∀ v : X, P.compactRationalAction σ.action (K i j) v.val = (planeJ F i j v).val := by
  let M := (mat).comp P.k.incl
  have hm : Function.Injective M := fun _ _ h ↦ Subtype.ext
    ((signatureComplexificationEquiv (Fin 0) (Fin r) (Fin 1) (Fin b)).injective (Subtype.ext h))
  let a : R := .inr (.inl 0)
  let z : R := .inr (.inr 0)
  have he : M (D.h.incl ((e) (.inr 0))) = Complex.I • M (K a z) :=
    (odd_turn_matrix P hθ D hD 0).trans (congrArg (Complex.I • ·) (hk a z).symm)
  have hc : Odd (Fintype.card R) := by
    refine ⟨b,?_⟩
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
    omega
  let δ := P.compactRationalAction σ.action
  exact restricted_odd_action hc (fun i j ↦ δ (K i j))
    (double_rotations M hm (oddEntry r b) K (fun i j _ ↦ hk i j) δ)
    (show a ≠ z by simp [a,z])
    (square_from_odd_axis M hm δ he (odd_rotation_square C (e) L hσ hψ)) X hx

#print axioms odd_compact_action
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
