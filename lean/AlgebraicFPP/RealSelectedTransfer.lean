import SharedGK.Modules.Basic
import AlgebraicFPP.RealHermitianTransfer
import AlgebraicFPP.RealInducingChoice
import AlgebraicFPP.RealAngularRealization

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

variable {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}

/-- The real assertion of Proposition 9.2 on the full orthogonal module.
The parameter is that of the given inducing representation in (25).
The compact type on the connected constituent is specified before
the spectrum is read. -/
theorem proposition92_real_of_inducing_spectrum
    (M : Matrices D n odd) (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
    (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
    (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (X : HC.{0} (ambient P ha)) (hX : Simple X) {δ : CompactType A₀}
    (hl : D.IsLowest (Representations.coaction (P := P.pairCoordinates)
      (R := ambientPresentation P ha) X.obj) δ)
    (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
    (η : M.fullCartan.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hv : M.HasInducingSpectrum hD hn hN hm ha K hP hk X u)
    (hi : GoodRangeSimple (P := P) ha)
    (hno : ¬ HasProperWeaklyGood ha X)
    {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (hf : HasAngularFactors (realDegrees μ) realKind u (fun k F ↦
      ∀ τ, RealChange μ F (decide (k.val = 1)) τ → VoganFactorTransfer R Z H (T.label τ) F))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = realSpectrum hN hm u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  letI := ambientPresentation P ha
  refine real_transfer_of_hermitian_factors R ha M hN hm X hX hi ?_ hno
    T Z H hf Λ e c he hΛ i hgap
  intro hu
  have hs := M.selected_spectrum_of_inducing hD hn hN hm ha K hP hk X hX hl hδ η
    (ABPTV.theorem23 P) hχ hv
  obtain ⟨F,hF⟩ := M.realized_of_selected_spectrum hD hn hN hm ha K hP hk X hX hl hδ η hχ hu hs
  exact ⟨F,(hF.stages hX η hχ).1⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
