import AlgebraicFPP.Symplectic.QuaternionicHaar
import AlgebraicFPP.Symplectic.QuaternionicSplitSpan
import AlgebraicFPP.Symplectic.SkewOnSplit
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullSplitAction

/-! The finite inducing modules for opposite continuous parameters. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open CompactMultiplicity

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "σ" => complexificationConjugation g₀
local notation "θ" => complexificationLieEquiv (P).theta
local notation "γ" => CoordinateConjugation.complexification A₀

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


local notation "ΓL" => ordinaryLeviPairConjugation s m d
local notation "R" t:max => quaternionicResidualOrdinarySplitLeviElement s m t
variable (lam : Fin s → ℕ)
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "η" t:max => quaternionicResidualOrdinaryLeviParameters s m lam t
local notation "W" t:max => quaternionicResidualOrdinaryNormalizedCoefficient s m lam t

/-- The compact invariant positive form pairs the two normalized
coefficients at opposite real parameters infinitesimally. -/
theorem quaternionic_normalized_skew (x : Fin s → ℝ) :
    ∃ b : (Z).V →ₗ⋆[ℂ] (Z).V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ Y : L, ∀ v w, b ((W (-x)).action ((ΓL).lie Y) v) w + b v ((W x).action Y w) = 0 := by
  letI : FiniteDimensional ℂ (Z).V := quaternionicResidualOrdinarySymmetricCoefficient_finite s m lam
  have ht (t : Fin s → ℝ) : (ΓL).lie (R t) = R t := by
    apply Subtype.ext
    change σ ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t) =
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t)
    rw [complexificationConjugation_tmul, map_one]
  refine skew_of_split (ΓL) (Z) (η x) (η (-x)) (fun t ↦ R t)
    (regular_levi_spanned s m) ht rfl rfl (quaternionic_ordinary_compact_form s m d (Z))
    (fun t ↦ ∑ i, 2 * (x i : ℂ) * (t i : ℂ))
    (quaternionicResidualOrdinaryNormalizedCoefficient_arbitrary_split_action s m lam x) ?_
  intro t w
  exact (quaternionicResidualOrdinaryNormalizedCoefficient_arbitrary_split_action s m lam (-x) t w).trans
    (congrArg (fun c : ℂ ↦ c • w) (by simp [mul_neg,neg_mul,Finset.sum_neg_distrib]))

end ClassicalFPP.SectionFive
