import SharedGK.Modules.Basic
import AlgebraicFPP.RealRestrictedLowest
import AlgebraicFPP.RealExtensionAlternative
import AlgebraicFPP.RealOrthogonalRestriction
import AlgebraicFPP.RealAngularRealization
import ClassicalFPP.SectionNineExtensionForms

/-! The signature in the extension case for a real general linear group. -/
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
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
  {A l V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V] {S : GKCoordinates (ℂ ⊗[ℝ] A) l}
  (R : S.Presentation) {γ : PairConjugation S} {Z : HC.{0} R.pair}
  (M : Matrices D n odd) (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha)) (hX : Simple X)
  {δ : CompactType A₀}
  (hl : D.IsLowest (Representations.coaction (P := P.pairCoordinates)
    (R := ambientPresentation P ha) X.obj) δ)
  (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
  (η : M.fullCartan.DominantRealParameter)

local notation "E₀" => ambientPresentation P ha

/-- For a module extending across the reflection, the spectrum and
the negative-index inequalities on the same list of exponents suffice.
The compact restriction is along the specified morphism of coordinate
algebras. Its constituents need satisfy only the usual branching rule. -/
theorem extension_of_spectral_transfer
    (hn₀ : 0 < n) (hs : column μ 1 ≤ n)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hno : ¬ HasProperWeaklyGood ha X) (hout : η.OutsideFPP)
    (hi : GoodRangeSimple (P := P) ha)
    (hu : SymmetricExponents (realDegrees μ) u)
    (hv : letI := ambientPresentation P ha
      M.HasSpectrum hN hm u
        (M.selectedParameter hD hn hN hm ha K hP hk X hX hl hδ η (ABPTV.theorem23 P)))
    (σ : RationalRepresentation A V) (T : OrthogonalTypes R σ N)
    (p : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] A₀))
    (j : (E₀).K →* R.K) (hj : ∀ k, R.point (j k) = ((E₀).point k).comp p.toAlgHom)
    (e : Representation.Equiv ((R.action σ).comp j) (isotropyRepresentation (E₀) D))
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (hJ : Function.Bijective J)
    (K' : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K'.complexPoints k) = K'.complexPoints k)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn (P := P) (E₀) X H)
    (hc : ∀ a, R.conjugatedPoint γ (j a) = j ((E₀).conjugatedPoint (P.pairCoordinatesConjugation hP) a))
    (hin : Function.Injective j)
    (t : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)) (ht : ∀ x, realLieConjugation g₀ (t x) = t (γ.lie x))
    (hts : Function.Surjective t)
    (hL : ∀ x v, J (Z.obj.lieAction x v) = X.obj.lieAction (t x) (J v))
    (hd : ∀ k, T.det k = 1 ∨ T.det k = -1)
    (hdj : ∀ k, T.det (j k) = 1) (ho : ∀ k, T.det k = 1 → ∃ a, j a = k)
    (r : R.K) (hr : R.conjugatedPoint γ r = r) (hi₂ : r * r = 1) (hdr : T.det r = -1)
    (hμ : (T.label μ).Occurs (inCoordinates R Z).coaction)
    (hb : ∀ τ : CompactType A₀, ∀ f : Representation.IntertwiningMap ((E₀).action τ.action)
      ((R.action (T.label μ).action).comp j), f.toLinearMap ≠ 0 →
        M.RestrictedType (by omega : n ≤ N) μ τ)
    (transfer : ∀ B : (inCoordinates R Z).InvariantHermitianForm γ, B.toForm.Nondegenerate →
      (∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) →
      ∀ k τ, RealChange μ ((realLists hN hm hu).data.factor k) (decide (k.val = 1)) τ →
        IndexComparison R Z B (T.label τ) ((realLists hN hm hu).data.factor k)) :
    IndefiniteOn H (ABPTV.firstLevel (E₀) D X) := by
  letI := ambientPresentation P ha
  obtain ⟨F,hF⟩ := M.realized_of_selected_spectrum hD hn hN hm ha K hP hk X hX hl hδ η hχ hu hv
  have hpos : ∃ i : Fin n, 1 < (fun _ : Fin n ↦ (2 : ℝ)) i := ⟨⟨0,hn₀⟩,one_lt_two⟩
  let Q := M.parabolic hD hn antitone_const hpos
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let L := (M.chambers hD hn antitone_const hpos).bottom hD hk hP
  have hlow := M.restricted_lowest L (E₀) X R Z hD hn hN (by omega) hm hs hδ hl j J hJ.1
    (T.label μ) hμ hb
  letI : Nontrivial (Fin (T.label μ).dim → ℂ) := (T.label μ).simple.1
  rcases TwoComponents.extension_form_or_indefinite R γ (E₀) K hP Z X j J H hH hc t ht hL
    T.det hd ho r hr hdr hin hdj hi₂ hts hJ hX D ha (R.action (T.label μ).action)
    (rational_compact_restriction R (E₀) p j hj (T.label μ).action) hlow with ⟨G,hg⟩|hneg
  · exact extension_indefinite R ha X σ T j J H
      (fun τ _ ↦ rational_compact_restriction R (E₀) p j hj (T.label τ).action) hm hlow
      F hX hi hF hno η hout hχ e (fun k ↦ decide (k.val = 1)) (angular_order hN hm hu) G
      hH hJ hg K' hreal hμ transfer
  · exact hneg

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
