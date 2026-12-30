import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicHermitianTransfer
import AlgebraicFPP.QuaternionicInducingChoice
import AlgebraicFPP.QuaternionicSelectedSpectrum

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
variable {μ : Fin n → ℕ} {u : Fin n → ℝ}

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {m : ℕ}
  {l : Type} [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A₀) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

/-- The quaternionic assertion of Proposition 9.2 for the exponents
of the actual angular inducing representation. -/
theorem proposition92_quaternionic_of_inducing_spectrum
    (hD : D.HasKillingNorm) (hm : Antitone μ)
    (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
    (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (X : HC.{0} (ambient P ha)) (hX : Simple X) {δ : CompactType A₀}
    (hl : D.IsLowest (Representations.coaction (P := P.pairCoordinates)
      (R := ambientPresentation P ha) X.obj) δ)
    (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
    (η : C.fullCartan.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hv : C.HasInducingSpectrum hD hm ha K hP hk X u)
    (hi : GoodRangeSimple (P := P) ha)
    (hno : ¬ HasProperWeaklyGood ha X)
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (hf : HasAngularFactors μ quaternionicKind u (fun _ F ↦
      ∀ τ, Change μ F τ → ∀ θ, D.IsHighestWeight θ (weight C.q (row τ)) →
        VoganFactorTransfer R Z H θ F))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = quaternionicSpectrum μ u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, D.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  letI := ambientPresentation P ha
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b h ↦ K.separating a b (fun t ↦ h (K.complexPoints t).ofConv)
  refine quaternionic_transfer_of_hermitian_factors C R ha hm X hX hi ?_ hno
    hA hk hδ Z H hf Λ e c he hΛ i hgap
  intro hu
  have hs := C.selected_spectrum_of_inducing hD hm ha K hP hk X hX hl hδ η
    (ABPTV.theorem23 P) hχ hv
  obtain ⟨F,hF⟩ := C.realized_of_selected_spectrum hD hm ha K hP hk X hX hl hδ η hχ hu hs
  exact ⟨F,(hF.stages hX η hχ).1⟩

end Matrices
end TypeC
end ClassicalFPP.SectionNine
