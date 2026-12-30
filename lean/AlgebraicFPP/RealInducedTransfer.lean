import SharedGK.Modules.Basic
import AlgebraicFPP.RealBalancedLength
import AlgebraicFPP.RealBalancedPlaneOrientation
import AlgebraicFPP.RealInducedSymmetry
import AlgebraicFPP.HermitianReflectionLift
import AlgebraicFPP.RealPartitionPlanes
import AlgebraicFPP.RealAngularRealization
import ClassicalFPP.SectionNineInducedForms

/-! Restriction of the induced module in the real case. -/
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
  {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l}
  (R : S.Presentation) {γ : PairConjugation S} {Z : HC.{0} R.pair}
  (M : Matrices D (m+1) false) (hD : D.HasKillingNorm) (hn : 2 ≤ m+1)
  (hN : N = 2*(m+1) + false.toNat) (hm : Admissible N μ)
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

/-- Assume the ordinary realization by plane representations, the branching rule, and uniqueness and signature
transfer for the indicated general linear data. In the case of an
induced module the determinant symmetry and the balance of the two
real residual lists then follow for the given module. -/
theorem induced_of_spectral_transfer
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hno : ¬ HasProperWeaklyGood ha X) (hout : η.OutsideFPP)
    (hi : GoodRangeSimple (P := P) ha)
    (hu : SymmetricExponents (realDegrees μ) u)
    (hv : letI := ambientPresentation P ha
      M.HasSpectrum hN hm u
        (M.selectedParameter hD (Or.inl hn) hN hm ha K hP hk X hX hl hδ η (ABPTV.theorem23 P)))
    (j : (E₀).K →* R.K)
    (d : R.K →* ℂ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (hj : ∀ k, d k = 1 → ∃ a, j a = k)
    (r : R.K) (hr : r * r = 1) (hdr : d r = -1)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (he : Function.Bijective fun v ↦ (J v,J (Z.obj.compactAction r v)))
    (hc : ∀ a, R.conjugatedPoint γ (j a) = j ((E₀).conjugatedPoint (P.pairCoordinatesConjugation hP) a))
    (hr₀ : R.conjugatedPoint γ r = r)
    (t : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)) (ht : ∀ x, realLieConjugation g₀ (t x) = t (γ.lie x))
    (hJ : ∀ x v, J (Z.obj.lieAction x v) = X.obj.lieAction (t x) (J v))
    (K' : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K'.complexPoints k) = K'.complexPoints k)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn (P := P) (E₀) X H)
    (π : (Fin N → ℕ) → CompactType A)
    (hμ : (π μ).Occurs (inCoordinates R Z).coaction)
    (huniq : ∀ T : Twisted d Z.obj.compactAction Z.obj.compactAction,
      (∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v)) →
      residualExponents μ u 0 = residualExponents μ u 1)
    (transfer : ∀ B : (inCoordinates R Z).InvariantHermitianForm γ, B.toForm.Nondegenerate →
      (∃ v ∈ (π μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) →
      ∀ k τ, RealChange μ ((realLists hN hm hu).data.factor k) (decide (k.val = 1)) τ →
        IndexComparison R Z B (π τ) ((realLists hN hm hu).data.factor k))
    (hb : ∀ τ, Admissible N τ → Branches (E₀) j (R.action (π τ).action)
      (M.Constituent (restrictRow (by omega : m+1 ≤ N) τ)))
    (hseries : letI := ambientPresentation P ha
      M.IsPairedPlaneSubquotient (R := E₀) (restrictRow (by omega : m+1 ≤ N) μ) X.obj) :
    IndefiniteOn H (ABPTV.firstLevel (E₀) D X) := by
  letI := ambientPresentation P ha
  obtain ⟨G,hg⟩ := TwoComponents.exists_induced_form R γ (E₀) K hP Z X j J H hH hc t ht hJ
    d hd hj r hr₀ hdr hr
  have hp : ∀ x v, J v = 0 → J (Z.obj.lieAction x v) = 0 := by
    intro x v hv
    rw [hJ,hv,map_zero]
  have hlift (k : R.K) (h : d k = 1) (v : Z.obj.V) (hv : J v = 0) :
      J (Z.obj.compactAction k v) = 0 := by
    obtain ⟨a,rfl⟩ := hj k h
    have h : J (Z.obj.compactAction (j a) v) = X.obj.compactAction a (J v) :=
      LinearMap.congr_fun (J.isIntertwining' a) v
    rw [h,hv,map_zero]
  have hbal := balanced_of_induction R Z d hd r hr hdr J.toLinearMap he hlift hp hm u huniq
  obtain ⟨F,hF⟩ := M.realized_of_selected_spectrum hD (Or.inl hn) hN hm ha K hP hk X hX hl hδ η hχ hu hv
  have hpos : ∃ i : Fin (m+1), 1 < (fun _ : Fin (m+1) ↦ (2 : ℝ)) i := ⟨0,one_lt_two⟩
  let Q := M.parabolic hD (Or.inl hn) antitone_const hpos
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let L := (M.chambers hD (Or.inl hn) antitone_const hpos).bottom hD hk hP
  have hle : m+1 ≤ N := by omega
  have hlen := (balanced_iff_twice_column hm).mp hbal
  have hs : column μ 1 ≤ m+1 := Nat.le_of_mul_le_mul_left (hlen.trans hN).le (by decide)
  have hδ' := hδ
  rw [planeRow_restrictRow hN hle hm hs] at hδ'
  let Q₀ := M.centered.parabolic (M.centered_norm hD) (Or.inl hn) antitone_const hpos
  letI := restrictedPresentation Q₀ (K.reductiveLevis hP Q₀)
  let L₀ := (M.centered.chambers (M.centered_norm hD) (Or.inl hn) antitone_const hpos).bottom
    (M.centered_norm hD) hk hP
  have heven := M.orientation_of_balanced hN hle hm hlen L₀ ha hX hl.1 hδ' hseries
  exact induced_indefinite L R ha X F hX hi hF hno η hout hχ (by omega) hle M (E₀).separates hk hm hbal δ hδ' hl
    H hH π (fun k ↦ decide (k.val = 1)) (angular_order hN hm hu) G j J r he hg K' hreal hμ transfer hb (IsPlaneSubquotient.evaluation (R := E₀) (M := M) heven ha (E₀).separates)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
