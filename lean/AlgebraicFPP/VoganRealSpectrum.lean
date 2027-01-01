import SharedGK.Modules.Basic
import AlgebraicFPP.RealResidualLists
import AlgebraicFPP.VoganAngularTransfer

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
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

/-- The ordinary quotient and the full Levi correspondent of the real
representation. The real sign characters and the discrete plane degrees
carry the same exponents in both descriptions. -/
def RealLeviSpectrum (Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop)
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair) : Prop :=
  letI := ambientPresentation P ha
  ∃ u : Fin (N - column μ 2) → ℝ,
    M.HasInducingSpectrum hD hn hN hm ha K hP hk X u ∧
    (∃ Y : GK.{0} R.pair, Std (realBlockParameters μ u) Y ∧ ∃ p : Y ⟶ Z.obj, Epi p) ∧
    ∃ Y : FullLevi,
      Y.Factors R Z (T.label μ) G.conjugation (realDegrees μ) realKind u
        (fun k θ ↦ θ = T.label (orthogonalSmall μ k))

theorem RealLeviSpectrum.standard (dw : SphericalAdjointStatement)
    {Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop}
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair)
    (h : RealLeviSpectrum R ha M hD hn hN K hP hk T X hm Std G Z) :
    RealStandardSpectrum R ha M hD hn hN K hP hk T X hm Std G Z := by
  letI := ambientPresentation P ha
  obtain ⟨u,hξ,hq,Y,hY⟩ := h
  exact ⟨u,hξ,hq,hY.real R Y Z dw T.label hm⟩

#print axioms RealLeviSpectrum.standard
end Matrices
end TypeBD
end ClassicalFPP.SectionNine
