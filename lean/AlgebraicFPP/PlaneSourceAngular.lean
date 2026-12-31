import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualHighest
import AlgebraicFPP.PlaneSpinorSize
import AlgebraicFPP.PlaneSourceProduct

/-! Construction of the even and odd compact rows from the inducing circles. -/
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




open OrdinaryInduction TauCeti.Comodule Representation
variable {A₁ m : Type} [CommRing A₁] [HopfAlgebra ℂ A₁] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates A₁ m} [M.Presentation] (N₀ : NormalizedData P.pairCoordinates M)
    (Z : Representations.{0} M) (rot : Fin r → AlgebraicGroupLieAlgebra ℂ A₁)
    {W G : Type} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {δ : Representation ℂ G W} [IsIrreducible δ]
include fit hn hk C in
theorem strings_of_circles (l : Fin r → ℕ) (hσ : D.IsHighestWeight σ ψ)
    (ha : ∀ i, 2 * ψ (signedAxes (e) o (.inl i)) = topValue l i)
    (hb : ∀ i, ψ (signedAxes (e) o (.inr i)) = 1/2)
    (U : CompactFactors (D₁) N K
      (fun i ↦ N (pairedTop o (i,false)) (pairedTop o (i,true))) l)
    (hl : ∀ i, 2 ≤ l i) (hdim : finrank ℂ W = 2 ^ (b - r))
    (hu : ∀ i, N₀.parabolicData.ambientPair.inclusion (rot i) =
      (2 : ℂ) • (D.h.incl (pairedPlane fit (signedAxes (e) o) i)).val)
    (T : CircleStrings l rot Z.coaction δ)
    (f : letI := planeSource N₀ σ; letI := Z.coaction; Hom ℂ A₁ (Fin σ.dim → ℂ) Z.V)
    (hf : letI := planeSource N₀ σ; letI := Z.coaction; f ≠ 0) :
    StringRows l (fun i ↦ tangentFunctional A₁ (rot i)) (planeSource N₀ σ) Z.coaction := by
  refine string_rows_at_source N₀ (Z := Z) U (pairedBottom fit o) rot T hl ?_ ?_
    (fun p ↦ product_at_point P hθ N K hn hk C.ambientConnected U (WithConv.toConv p)) f hf
  · rw [hdim,←pow_add,Nat.sub_add_cancel fit,odd_size fit o P hθ D hD C N K hn hk l hσ ha hb U]
  intro i
  rw [hu]
  apply congrArg ((2:ℂ) • ·)
  apply congrArg Subtype.val
  apply axis_injective P
  exact (paired_matrix fit o P hθ D hD i).trans (by
    change Complex.I • _ =
      (mat) (Complex.I • ((N _ _).val + (K _ _).val))
    rw [map_smul,map_add,hn,hk]
    rfl)

#print axioms strings_of_circles
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
