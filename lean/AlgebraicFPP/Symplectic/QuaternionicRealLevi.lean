import AlgebraicFPP.Symplectic.RealStabilizer
import AlgebraicFPP.Symplectic.CartanInductionTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFourOriginalPairConjugation

/-! Conjugation on the ordinary quaternionic Levi and its compact subgroup. -/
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

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


open private compact_restriction_conjugation tangent_conjugation_natural from ClassicalFPP.SectionFourOriginalPairConjugation

/-- Conjugation on the coordinate algebra of the compact stabilizer
of the real split element. -/
def ordinaryLeviCompactConjugation : CoordinateConjugation B :=
  (γ).quotient (r) (quaternionicLieCentralizerRestriction_surjective (s + m) s H)
    (real_stabilizer_kernel (originalQuaternionicSymplecticCartanPair_real (s + m) s)
      S (r) (quaternionicLieCentralizerRestriction_kernel (s + m) s H))

local notation "δ" => ordinaryLeviCompactConjugation s m d

theorem ordinaryLeviCompactConjugation_apply (x : A) :
    (δ).equiv (r x) = r ((γ).equiv x) :=
  (γ).quotient_apply (r) (quaternionicLieCentralizerRestriction_surjective (s + m) s H)
    (real_stabilizer_kernel (originalQuaternionicSymplecticCartanPair_real (s + m) s)
      S (r) (quaternionicLieCentralizerRestriction_kernel (s + m) s H)) x

theorem ordinaryLevi_conjugate (X : G) (hX : X ∈ L) : σ X ∈ L := by
  change ⁅H, X⁆ = 0 at hX
  change ⁅H, σ X⁆ = 0
  have he : σ H = H := by rw [complexificationConjugation_tmul, map_one]
  have hc := (σ).map_lie H X
  rw [hX, map_zero, he] at hc
  exact hc.symm

theorem ordinaryLevi_theta (X : G) (hX : X ∈ L) : θ X ∈ L := by
  change ⁅H, X⁆ = 0 at hX
  change ⁅H, θ X⁆ = 0
  have he : θ H = -H := by
    have hs : (P).theta S = -S := quaternionicResidualSplitElement_theta s m d
    rw [complexificationLieEquiv_tmul, hs, TensorProduct.tmul_neg]
  have hc := (θ).map_lie H X
  rw [hX, map_zero, he, neg_lie] at hc
  exact neg_eq_zero.mp hc.symm

theorem ordinaryLevi_trace_ad (X : L) :
    LinearMap.trace ℂ (L) (ad ℂ (L) X) = 0 :=
  trace_ad_eq_zero_of_cartan_stable (P) (L)
    (ordinaryLevi_conjugate s m d) (ordinaryLevi_theta s m d) X

def ordinaryLeviConjugation : (L) ≃ₛₗ[starRingEnd ℂ] (L) where
  toFun X := ⟨σ X.val, ordinaryLevi_conjugate s m d X.val X.property⟩
  invFun X := ⟨σ X.val, ordinaryLevi_conjugate s m d X.val X.property⟩
  left_inv X := Subtype.ext (complexificationConjugation_involutive g₀ X.val)
  right_inv X := Subtype.ext (complexificationConjugation_involutive g₀ X.val)
  map_add' X Y := Subtype.ext (map_add (σ) X.val Y.val)
  map_smul' z X := Subtype.ext (complexificationConjugation_smul g₀ z X.val)

/-- The restriction of the ambient real structure to the entire
ordinary pair, including the compact stabilizer. -/
def ordinaryLeviPairConjugation : PairConjugation M :=
  let R := quaternionicLieCentralizerRestrictionPair (s + m) s H
  let ρ := compact_restriction_conjugation R (Γ) (δ)
    (fun x ↦ (ordinaryLeviCompactConjugation_apply s m d x).symm)
    (tangent_conjugation_natural (r) (γ) (δ)
      (fun x ↦ (ordinaryLeviCompactConjugation_apply s m d x).symm))
  ρ.restrictLie (L).incl Subtype.val_injective (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m d)
    (ordinaryLeviConjugation s m d) (fun _ ↦ rfl)

end ClassicalFPP.SectionFive
