import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualAlgebras
import AlgebraicFPP.PlaneCartanSplit

/-! Highest vectors of the cyclic even and odd factors. -/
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
variable (N : CompactRowIndex (Fin 0) (Fin r) → CompactRowIndex (Fin 0) (Fin r) → P.k)
  (K : CompactRowIndex (Fin 1) (Fin b) → CompactRowIndex (Fin 1) (Fin b) → P.k)
  (hn : ∀ i j, (signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)) (N i j).val =
    skewUnit (.inl j) (.inl i))
  (hk : ∀ i j, (signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)) (K i j).val =
    skewUnit ((oddEntry r b) j) ((oddEntry r b) i))


local notation "D₁" => P.compactRationalAction σ.action

omit [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))] in
theorem axis_injective : Function.Injective (fun x : P.k ↦ (mat) x.val) :=
  fun _ _ h ↦ Subtype.ext
    ((signatureComplexificationEquiv (Fin 0) (Fin r) (Fin 1) (Fin b)).injective (Subtype.ext h))

include hn fit in
theorem even_element (i : Fin r) :
    D.h.incl (signedAxes (e) o (.inl i)) =
      Complex.I • N (pairedTop o (i,false)) (pairedTop o (i,true)) := by
  apply axis_injective P
  change (mat) (D.h.incl (signedAxes (e) o (.inl i))).val =
    (mat) (Complex.I • (N _ _).val)
  rw [even_turn_matrix fit,map_smul,hn];rfl

include hk in
theorem odd_element (i : Fin b) :
    D.h.incl (signedAxes (e) o (.inr i)) = Complex.I • K (.inr (.inl i)) (.inr (.inr i)) := by
  apply axis_injective P
  change (mat) (D.h.incl (signedAxes (e) o (.inr i))).val =
    (mat) (Complex.I • (K _ _).val)
  rw [odd_unchanged,odd_turn_matrix,map_smul,hk]

include hn hk fit C in
theorem actual_highest (G : PlaneCoordinates D (e))
    (l : Fin r → ℕ) (hσ : D.IsHighestWeight σ ψ)
    (ha : ∀ i, 2 * ψ (signedAxes (e) o (.inl i)) = topValue l i)
    (hb : ∀ i, ψ (signedAxes (e) o (.inr i)) = 1/2) :
    ∃ u, HighestRows (operators (D₁) N) (operators (D₁) K) u
      (evenOperators (signedAxes (e) o) (D₁)) (oddOperators (signedAxes (e) o) (D₁)) l
      (fun _ ↦ 1/2) := by
  refine highest_rows C (e) G o hσ ha hb (actual_rows P hθ D C N K hn hk σ) ?_ ?_
  · intro i
    change (2:ℂ) • (D₁) (D.h.incl _) ∈ _
    rw [even_element fit o P hθ D hD N hn,map_smul]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (TwoRows.mem _ _ _ _) _) _
  · intro i
    change (D₁) (D.h.incl _) ∈ _
    rw [odd_element o P hθ D hD K hk,map_smul]
    exact Subalgebra.smul_mem _ (TwoRows.mem _ _ _ _) _

#print axioms actual_highest
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
