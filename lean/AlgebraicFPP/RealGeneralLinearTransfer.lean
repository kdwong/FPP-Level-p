import SharedGK.Modules.Basic
import AlgebraicFPP.AngularSortedSpectrum
import AlgebraicFPP.RealAngular
import ClassicalFPP.SectionNineRealTransfer
import AlgebraicFPP.VoganIndexInequality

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

/-- The real transfer in Proposition 9.2, for the angular data of (25).
The compact group of the full module is orthogonal. The exclusion of
proper induction is applied to its specified connected constituent.
The comparison of the multiplicity forms is the one in [V86, 10.2(b)]. -/
theorem real_angular_transfer
    (M : Matrices D n odd)
    (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
    (hu : SymmetricExponents (realDegrees μ) u)
    (F : Angular P M.fullCartan (realLists hN hm hu).data)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X M.fullCartan F.H₀ F.parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, RealChange μ ((realLists hN hm hu).data.factor k) (decide (k.val = 1)) τ →
      VoganFactorTransfer R Z H (T.label τ) ((realLists hN hm hu).data.factor k))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = realSpectrum hN hm u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨k,j,hj⟩ := (F.alternative_of_decreasing ha X
    Λ e c he hX hi hs hΛ i hgap).resolve_left hno
  obtain ⟨τ,_,ht,hv⟩ := real_transfer_at R σ (D := (realLists hN hm hu).data)
    T hm H (fun k ↦ decide (k.val = 1)) (angular_order hN hm hu)
    (fun k τ h ↦ (transfer k τ h).comparison) k j hj
  exact ⟨T.label τ,ht,hv⟩

/-- The canonical angular coordinates give the same sign comparison. -/
theorem real_general_linear_transfer
    (M : Matrices D n odd) (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
    (hu : SymmetricExponents (realDegrees μ) u)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X M.fullCartan (M.angular hD hn hN hm hu).H₀
      (M.angular hD hn hN hm hu).parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, RealChange μ ((realLists hN hm hu).data.factor k) (decide (k.val = 1)) τ →
      VoganFactorTransfer R Z H (T.label τ) ((realLists hN hm hu).data.factor k))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = realSpectrum hN hm u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 :=
  real_angular_transfer R ha M hN hm hu (M.angular hD hn hN hm hu) X hX hi hs hno
    T Z H transfer Λ e c he hΛ i hgap

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
