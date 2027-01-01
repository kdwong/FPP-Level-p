import SharedGK.Modules.Basic
import AlgebraicFPP.RealSpectralTransfer
import AlgebraicFPP.OrthogonalPlaneChoice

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

include hD in
/-- Passage to the connected group, for both parities. The hypotheses
on the full general linear group refer to the module with the chosen
lowest type, the actual central character, and its two possible
restrictions. -/
theorem firstLevel_of_spectral_transfer (U : CompactTorusMap D M.axes 1)
    (horb : P.CompactOrbits) (hi : GoodRangeSimple (P := P) ha)
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (hv : ∀ {E : CompactWeightData P} (L : Matrices E (m+1) odd) (hE : E.HasKillingNorm)
      (F : OrthogonalData R ha L hP (by omega : m+1 ≤ N) σ T),
      F.cover = G.cover → F.conjugation = G.conjugation → M.Reindexes L →
      ∀ (X : HC.{0} (ambient P ha)) (hX : Simple X)
      (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (E₀) X H →
      ∀ (η : L.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood ha X →
      ∀ (δ : CompactType A₀) (μ : Fin N → ℕ) (hm : Admissible N μ), column μ 1 ≤ m+1 →
      ∀ (hl : E.IsLowest (Representations.coaction (P := P.pairCoordinates)
        (R := E₀) X.obj) δ)
        (hδ : E.IsHighestWeight δ (weight L.q (planeRow hN μ)))
        (Z : HC.{0} R.pair)
        (f : Representation.IntertwiningMap (Z.obj.compactAction.comp F.cover.i)
          X.obj.compactAction),
        Simple Z → (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (F.cover.p x) (f v)) →
        (Function.Bijective f ∨ Function.Bijective fun v ↦
          (f v,f (Z.obj.compactAction F.cover.cosets.r v))) →
        (T.label μ).Occurs (inCoordinates R Z).coaction →
        (∃ B : (inCoordinates R Z).InvariantHermitianForm F.conjugation, B.toForm.Nondegenerate) →
        SpectralTransfer R ha L hE hn hN K hP hk T X hm F Z f) :
    FirstLevelAssertion ha D M.fullCartan := by
  intro X H Λ hX hH hχ hno hout
  obtain ⟨E,L,F,η,δ,μ,hF,hΓ,hM,hE,e,hm,hs,hl,hδ,he⟩ :=
    M.choose_planes_with_cover R ha hD U hN G horb X hX Λ
  have hc : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter := by
    rw [e]
    exact hχ
  have ho := (PositiveCartan.outside_iff_of_same_character e).mpr hout
  rw [← he]
  exact indefinite_of_spectral_transfer R ha L hE hn hN K hP hk T X hX hm hl hδ η hs F
    H hH hc hno ho hi (hv L hE F hF hΓ hM X hX H hH η hc hno δ μ hm hs hl hδ)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
