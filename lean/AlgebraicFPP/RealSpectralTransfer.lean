import AlgebraicFPP.RealSpectralData
import AlgebraicFPP.RealAllPlaneSeries
import AlgebraicFPP.VoganIndexInequality
import AlgebraicFPP.RealInducingChoice
import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.RealFullOrthogonalModule
import AlgebraicFPP.RealFullHermitian
import AlgebraicFPP.RealExtensionTransfer
import AlgebraicFPP.RealInducedTransfer
import AlgebraicFPP.RealReflectionParity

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
  (hl : letI := ambientPresentation P ha
    D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) (ambientPresentation P ha) X).coaction δ)
  (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
  (η : M.fullCartan.DominantRealParameter)

private theorem rank_le_dimension {m N : ℕ} {odd : Bool}
    (h : N = 2 * (m + 1) + odd.toNat) : m + 1 ≤ N := by
  omega

include hX hl hδ in
/-- The connected signature conclusion for a fixed choice of planes.
Neither a choice of extension nor the occurrence of the prescribed
full orthogonal type is assumed. The spectral assertion is used only
after the full module is known to be Hermitian, as on p. 66. -/
theorem indefinite_of_spectral_transfer (hs : column μ 1 ≤ m+1)
    (G : OrthogonalData R ha M hP (rank_le_dimension hN) σ T)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := P) (E₀) X H)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hno : ¬ HasProperWeaklyGood ha X) (hout : η.OutsideFPP)
    (hi : GoodRangeSimple (P := P) ha)
    (hv : ∀ (Z : HC.{0} R.pair)
      (f : Representation.IntertwiningMap (Z.obj.compactAction.comp G.cover.i) X.obj.compactAction),
      Simple Z → (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (G.cover.p x) (f v)) →
      (Function.Bijective f ∨
        Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction G.cover.cosets.r v))) →
      (T.label μ).Occurs (inCoordinates R Z).coaction →
      (∃ B : (inCoordinates R Z).InvariantHermitianForm G.conjugation, B.toForm.Nondegenerate) →
      SpectralTransfer R ha M hD hn hN K hP hk T X hm G Z f) :
    IndefiniteOn H (ABPTV.firstLevel (E₀) D X) := by
  letI := ambientPresentation P ha
  have hpos : ∃ i : Fin (m+1), 1 < (fun _ : Fin (m+1) ↦ (2 : ℝ)) i := ⟨0,one_lt_two⟩
  let Q := M.parabolic hD hn antitone_const hpos
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let L := (M.chambers hD hn antitone_const hpos).bottom hD hk hP
  obtain ⟨Z,f,hZ,hlie,hf,ho⟩ := full_orthogonal_module R ha G.cover T X L M hN (rank_le_dimension hN)
    hm hs G.compact.linearlyReductive G.determinant G.exhaustive G.branching hX δ hl.1 hδ
  rcases full_form_or_indefinite R ha M hD hn hN K hP T X hX hm hl hδ L hs G
    H hH Z f hlie hf ho with hform|hneg
  · obtain ⟨u,hu,hv₀,huniq,transfer₀,hseries⟩ := hv Z f hZ hlie hf ho hform
    have hv' := M.selected_spectrum_of_inducing hD hn hN hm ha K hP hk X hX hl hδ η
      (ABPTV.theorem23 P) hχ hv₀
    have transfer := fun B hB hp k τ hc ↦ (transfer₀ B hB hp k τ hc).comparison
    rcases hf with hf|hf
    · exact extension_of_spectral_transfer R M hD hn hN hm ha K hP hk X hX hl hδ η
        (by omega) hs hχ hno hout hi hu hv' σ T
        (ReflectionPair.coordinateMap (E₀) R G.cover) G.cover.i
        (ReflectionPair.coordinate_point (E₀) R G.cover) G.isotropy f hf G.compact G.real_points H hH
        G.subgroup G.cover.cosets.injective G.cover.p G.lie G.cover.surjective hlie
        (G.determinant.symm ▸ G.cover.cosets.signs)
        (G.determinant.symm ▸ G.cover.cosets.positive)
        (G.determinant.symm ▸ G.cover.cosets.kernel)
        G.cover.cosets.r G.reflection G.cover.cosets.square
        (G.determinant.symm ▸ G.cover.cosets.negative) ho (G.branching μ hm) transfer
    obtain ⟨hlen,heq⟩ := parity_of_reflection R G.cover X Z f hf hlie hm u huniq
    cases odd with
    | true => simp only [Bool.toNat_true] at hN; omega
    | false =>
      have hn' : 2 ≤ m+1 := hn.resolve_right (by decide)
      exact induced_of_spectral_transfer R M hD hn' hN hm ha K hP hk X hX hl hδ η
        hχ hno hout hi hu hv' G.cover.i G.cover.cosets.det G.cover.cosets.signs G.cover.cosets.kernel
        G.cover.cosets.r G.cover.cosets.square G.cover.cosets.negative f hf G.subgroup G.reflection
        G.cover.p G.lie hlie G.compact G.real_points H hH T.label ho huniq transfer
        (branches_even R ha G.cover M (rank_le_dimension hN) G.branching) (hseries rfl hf heq).paired
  · exact hneg

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
