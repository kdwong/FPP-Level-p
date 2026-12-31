import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualHighest
import AlgebraicFPP.PlaneOddSize

/-! Size of the odd compact factor at the exceptional cut. -/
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



include hn hk fit C in
theorem odd_size (l : Fin r → ℕ) (hσ : D.IsHighestWeight σ ψ)
    (ha : ∀ i, 2 * ψ (signedAxes (e) o (.inl i)) = topValue l i)
    (hb : ∀ i, ψ (signedAxes (e) o (.inr i)) = 1/2)
    (U : CompactFactors (D₁) N K
      (fun i ↦ N (pairedTop o (i,false)) (pairedTop o (i,true))) l) :
    finrank ℂ U.second = 2 ^ b := by
  obtain ⟨v,hv,hc,hp⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ ψ).mp hσ
  let E := signedRowAxis (Fin 1) (fun _ : Fin b ↦ false)
  refine U.full_spin_size E v hv (fun x h₁ h₂ ↦ ?_)
  have he : ∀ H : D.h, (D₁) (H : P.k) x = ψ H • x := by
    apply (split_eigenvector (signedAxes (e) o) (D₁) (β := fun _ ↦ 1/2) ha hb).mpr
    constructor
    · intro i
      change (2:ℂ) • (D₁) (D.h.incl _) x = _
      rw [even_element fit o P hθ D hD N hn,map_smul,LinearMap.smul_apply,h₁,smul_smul,smul_smul,
        show (2:ℂ)*Complex.I*(-Complex.I/2*topValue l i) = topValue l i by
          linear_combination -topValue l i * Complex.I_mul_I]
    intro i
    change (D₁) (D.h.incl _) x = (1/2:ℂ) • x
    rw [odd_element o P hθ D hD K hk,map_smul,LinearMap.smul_apply]
    change Complex.I • (D₁) (K (E (i,false)) (E (i,true))) x = _
    rw [h₂,smul_smul,show Complex.I * (-Complex.I / 2) = 1/2 by
      linear_combination -1/2 * Complex.I_mul_I]
  rw [←C.compact_highest_eigenline σ ψ v hv hc hp]
  exact End.mem_eigenspace_iff.mpr (he _)

#print axioms odd_size
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
