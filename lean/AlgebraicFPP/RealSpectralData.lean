import SharedGK.Modules.Basic
import AlgebraicFPP.RealAllPlaneSeries
import AlgebraicFPP.VoganIndexInequality
import AlgebraicFPP.RealInducingSpectrum
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.RealFullOrthogonalModule
import AlgebraicFPP.RealReflectionParity

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "E₀" => ambientPresentation P ha

variable (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
  (hn : 2 ≤ m+1 ∨ odd = true) (hN : N = 2*(m+1) + odd.toNat)
  (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
  (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
  (X : HC.{0} (ambient P ha)) (hX : Simple X)
  {δ : CompactType A₀} {μ : Fin N → ℕ} (hm : Admissible N μ)
  (hl : D.IsLowest (Representations.coaction (P := P.pairCoordinates)
    (R := E₀) X.obj) δ)
  (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
  (η : M.fullCartan.DominantRealParameter)

/-- The inducing exponents, uniqueness under twisting, and signature
comparisons are required on the same simple module for the full pair.
The plane realization is required only when the two residual lists
coincide and the paired projections form an isomorphism. All orientations are included
in the inducing coefficient. -/
def SpectralTransfer (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair)
    (f : Representation.IntertwiningMap (Z.obj.compactAction.comp G.cover.i) X.obj.compactAction) :
    Prop :=
  letI := ambientPresentation P ha
  ∃ u : Fin (N - column μ 2) → ℝ, ∃ hu : SymmetricExponents (realDegrees μ) u,
    M.HasInducingSpectrum hD hn hN hm ha K hP hk X u ∧
    (∀ d : Twisted G.cover.cosets.det Z.obj.compactAction Z.obj.compactAction,
      (∀ x v, d.e (Z.obj.lieAction x v) = Z.obj.lieAction x (d.e v)) →
      residualExponents μ u 0 = residualExponents μ u 1) ∧
    (∀ B : (inCoordinates R Z).InvariantHermitianForm G.conjugation, B.toForm.Nondegenerate →
      (∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) →
      ∀ k τ, RealChange μ ((realLists hN hm hu).data.factor k) (decide (k.val = 1)) τ →
        VoganFactorTransfer R Z B (T.label τ) ((realLists hN hm hu).data.factor k)) ∧
    (∀ h : odd = false, Function.Bijective (fun v ↦ (f v,f (Z.obj.compactAction G.cover.cosets.r v))) →
      residualExponents μ u 0 = residualExponents μ u 1 →
      IsAllPlaneSubquotient (R := E₀) (h ▸ M : Matrices D (m+1) false)
        (restrictRow (by omega : m+1 ≤ N) μ) X.obj)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
