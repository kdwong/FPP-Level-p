import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenTurns
import AlgebraicFPP.PlaneOddAction
import AlgebraicFPP.PlaneBlockGenerators

/-! The two commuting algebras on an actual compact signature type. -/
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

include hθ hn hk C in
theorem actual_rows (σ : CompactType A) :
    TwoRows (operators (P.compactRationalAction σ.action) N)
      (operators (P.compactRationalAction σ.action) K) := by
  let M := (mat).comp P.k.incl
  have hm : Function.Injective M := fun _ _ h ↦ Subtype.ext
    ((signatureComplexificationEquiv (Fin 0) (Fin r) (Fin 1) (Fin b)).injective (Subtype.ext h))
  have hb (i : (J)) :
      (Sum.elim (fun _ : L ↦ true) (fun _ : R ↦ false)) i =
      orthogonalRowColor (Fin 0) (Fin r) (Fin 1) (Fin b) i := by cases i <;> rfl
  have hm' (x : P.k) : M x = signatureRealCompactMatrix P (P.compactTangentEquiv x) := by
    change (mat) x.val = (mat) (P.inclusion _)
    rw [P.compactTangentEquiv_inclusion]
  refine TwoRows.of_skew_blocks (P.compactRationalAction σ.action) M hm N K hn hk ?_ ?_ ?_
  · intro z
    rw [hm']
    exact (signatureRealCompactMatrix_properties P hθ _).1
  · intro z i j hij
    rw [hb,hb] at hij
    rw [hm']
    exact (signatureRealCompactMatrix_properties P hθ _).2 _ _ hij
  exact P.compactType_lieIrreducible_of_connected C.ambientPoints
    (P.compactTypeGKModule C.ambientPoints σ)
    C.ambientConnected (P.compactTypeGKModule_irreducible C.ambientPoints σ)

end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
