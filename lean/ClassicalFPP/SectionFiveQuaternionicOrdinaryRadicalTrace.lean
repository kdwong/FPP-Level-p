import ClassicalFPP.SectionFiveQuaternionicOrdinaryBorel
import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalization
import ClassicalFPP.SectionFourPositiveRootTrace

/-! The ordinary half-density on the original quaternionic full Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

universe u

private theorem ordinary_halfDensity_of_trace
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (R : RelativeNormalizedInductionData P M)
    (e : N.parabolicData = R) (h : LieSubalgebra ℂ g) (χ : h → ℂ)
    (ht : ∀ (H : h) (X : R.parabolic), X.val = H.val →
      LinearMap.trace ℂ R.radical.V (R.radical.action X) = χ H)
    (H : h) (X : N.parabolicData.parabolic) (hX : X.val = H.val) :
    N.halfDensity.differential X = (1 / 2 : ℂ) * χ H := by
  subst R
  exact (N.halfTrace X).trans (congrArg ((1 / 2 : ℂ) * ·) (ht H X hX))

private theorem radical_trace_of_positive_range
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (R : RelativeNormalizedInductionData P M)
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y : h)
    (hrange : LinearMap.range R.radicalEmbedding = (positiveRootSubalgebra h Y).toSubmodule)
    (H : h) (X : R.parabolic) (hX : X.val = H.val) :
    LinearMap.trace ℂ R.radical.V (R.radical.action X) =
      ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val Y).re), α.val H := by
  let U := positiveRootSubalgebra h Y
  let e : R.radical.V ≃ₗ[ℂ] U :=
    (LinearEquiv.ofInjective R.radicalEmbedding R.radical_injective).trans
      (LinearEquiv.ofEq _ _ hrange)
  let D := e.conj (R.radical.action X)
  have hD (u : U) : (D u : g) = ⁅H.val, u.val⁆ := by
    have he (v : R.radical.V) : (e v : g) = R.radicalEmbedding v := rfl
    change (e (R.radical.action X (e.symm u)) : g) = _
    rw [he, R.radical_action, ← he, e.apply_symm_apply, hX]
  exact (LinearMap.trace_conj' (R.radical.action X) e).symm.trans
    (positiveRoot_trace_eq_sum h Y H D hD)

/-- A semisimple real adjoint grading defines the same positive algebra
in every nilpotent subalgebra containing its grading element. -/
theorem positiveRootSubalgebra_eq_adjointGradingRadical
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [LieRing.IsNilpotent h] (Y : h)
    (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ g Y.val).eigenspace z) = ⊤)
    (hr : ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅Y.val, x⁆ = z • x → z.im = 0) :
    positiveRootSubalgebra h Y = adjointGradingRadical Y.val := by
  apply LieSubalgebra.toSubmodule_injective
  rw [adjointGradingRadical_toSubmodule Y.val hA hr]
  simpa only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule] using
    (semisimpleAdjoint_real_grading_eq h Y hA hr (fun r ↦ 0 < r)).symm

namespace SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "Hₛ" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "Y" => quaternionicOrdinarySplitCartanElement s m
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "U" => positiveRootSubalgebra h Y

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private theorem relative_parabolic : (R).parabolic = q := rfl
private theorem normalized_relative : (N).parabolicData = R := rfl

attribute [local irreducible] quaternionicResidualOrdinaryRelativeData
  quaternionicResidualOrdinaryNormalizedData

/-- The original ordinary radical is the positive algebra of the split
grading on the prescribed full Cartan. -/
theorem quaternionicOrdinaryRadical_eq_positiveRootSubalgebra :
    quaternionicResidualOrdinaryRadical s m d = U := by
  symm
  apply positiveRootSubalgebra_eq_adjointGradingRadical h Y
  · apply top_unique
    rw [← quaternionicResidualSplit_real_eigenspaces_eq_top s m d]
    exact iSup_le fun r ↦ le_iSup (fun z : ℂ ↦
      (LieAlgebra.ad ℂ G Hₛ).eigenspace z) (r : ℂ)
  · exact (P).split_adjoint_eigenvalue_real
      (quaternionicResidualSplitElement s m d)
      (quaternionicResidualSplitElement_theta s m d)

/-- The prescribed full Cartan inclusion into the original ordinary parabolic. -/
def quaternionicOrdinaryCartanLift : h →ₗ⁅ℂ⁆ (N).parabolicData.parabolic :=
  LieSubalgebra.inclusion (by
    rw [normalized_relative, relative_parabolic]
    exact quaternionicOrdinaryFullCartan_le_parabolic s m)

/-- The actual radical representation has the root trace already proved
in Section 4, with positivity determined by the original split grading. -/
theorem quaternionicOrdinaryRadical_trace_cartan (H : h) (X : (R).parabolic)
    (hX : X.val = H.val) :
    LinearMap.trace ℂ (R).radical.V
      ((R).radical.action X) =
        ∑ α ∈ Finset.univ.filter (fun α : (h).root ↦ 0 < (α.val Y).re), α.val H := by
  have hrange : LinearMap.range (R).radicalEmbedding = (U).toSubmodule := by
    rw [quaternionicResidualOrdinaryRelativeData_radical_range,
      quaternionicOrdinaryRadical_eq_positiveRootSubalgebra]
  exact radical_trace_of_positive_range R h Y hrange H X hX

/-- The ordinary normalization is exactly the half-sum of the roots
strictly positive on the original split grading. -/
theorem quaternionicOrdinaryHalfDensity_cartan (H : h) :
    (N).halfDensity.differential (quaternionicOrdinaryCartanLift s m H) =
      (1 / 2 : ℂ) * ∑ α ∈ Finset.univ.filter
        (fun α : (h).root ↦ 0 < (α.val Y).re), α.val H := by
  exact ordinary_halfDensity_of_trace N R (normalized_relative s m) h
    (fun X ↦ ∑ α ∈ Finset.univ.filter (fun α : (h).root ↦ 0 < (α.val Y).re), α.val X)
    (quaternionicOrdinaryRadical_trace_cartan s m) H (quaternionicOrdinaryCartanLift s m H) rfl

end SectionFive
end ClassicalFPP
