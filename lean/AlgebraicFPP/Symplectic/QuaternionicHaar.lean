import AlgebraicFPP.Symplectic.ClosedFibreForm
import AlgebraicFPP.Symplectic.QuaternionicRealLevi
import AlgebraicFPP.Symplectic.ClosedRealSubgroup
import AlgebraicFPP.Symplectic.ProductRealPoints
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity

/-! Positivity on the compact subgroups of quaternionic ordinary induction. -/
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

variable (s m : ℕ) (d : Fin s → ℝ)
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
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)

open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

local notation "R[" t "]" => quaternionicCompactCoordinateAlgebra t
local notation "K[" t "]" => points ℝ (Spec (CommRingCat.of R[t])) ℝ
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation "δ" => ordinaryLeviCompactConjugation s m d

private local instance (t : ℕ) : TopologicalSpace K[t] :=
  realPointsTopology (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : IsTopologicalGroup K[t] :=
  realPoints_isTopologicalGroup («G» := Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : T2Space K[t] :=
  realPoints_t2Space (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : CompactSpace K[t] :=
  compactSpace_quaternionicCompactRealPoints t


/-- Normalized integration on the original product of compact
symplectic groups. -/
theorem quaternionic_product_integral :
    ∃ y : A →ₗ[ℂ] ℂ, y 1 = 1 ∧
      (∀ k a, y (atPoint (κ k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = y a) ∧
      (∀ a, y ((γ).equiv a) = conj (y a)) ∧ (∀ a ≠ 0, 0 < (y ((γ).equiv a * a)).re) := by
  obtain ⟨hs, hf⟩ := quaternionicCompactPair_real_points (s + m) s
  obtain ⟨y, h₁, _, ht, hr, hp⟩ := exists_positive_compact_integral (γ) (κ)
    (continuous_productPointHom R[s + m] R[s] _ _
      (CompactRealPoints.continuous_evaluation R[s + m])
      (CompactRealPoints.continuous_evaluation R[s])) hs hf
  exact ⟨y, h₁, ht, hr, hp⟩

/-- The compact stabilizer of a quaternionic split element, with its
original compact topology and the induced separating family of points. -/
theorem quaternionic_ordinary_stabilizer :
    ∃ T : Subgroup (K[s + m] × K[s]), IsClosed (T : Set (K[s + m] × K[s])) ∧
      ∃ u : T →* WithConv (B →ₐ[ℂ] ℂ), (∀ b, Continuous fun k ↦ (u k).ofConv b) ∧
        SeparatingPointFamily (fun k ↦ (u k).ofConv) ∧ ∀ k, (δ).point (u k) = u k := by
  obtain ⟨hs, hf⟩ := quaternionicCompactPair_real_points (s + m) s
  have hB : AlgebraicPointsSeparate B := (inferInstance : (M).Presentation).separates
  obtain ⟨T, hT, u, hu, hsep, hfix, _⟩ :=
    closed_real_subgroup (γ) (δ) (κ)
      (continuous_productPointHom R[s + m] R[s] _ _
        (CompactRealPoints.continuous_evaluation R[s + m])
        (CompactRealPoints.continuous_evaluation R[s])) hs hf
      (product_real_points_full R[s + m] R[s]) (r)
      (ordinaryLeviCompactConjugation_apply s m d)
      (quaternionicLieCentralizerRestriction_surjective (s + m) s H) hB
  exact ⟨T, hT, u, hu, hsep, hfix⟩

/-- Finite rational inducing representations admit an invariant
positive form on the compact subgroup of the ordinary Levi. -/
theorem quaternionic_ordinary_compact_form
    (Z : Representations.{0} M) [FiniteDimensional ℂ Z.V] :
    HasCompactFibreForm (δ) Z :=
  closed_subgroup_fibre_form (K := K[s + m] × K[s]) («P» := M) (δ)
    (quaternionic_ordinary_stabilizer s m d) Z

end ClassicalFPP.SectionFive
