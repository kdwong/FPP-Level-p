import ClassicalFPP.SectionFiveQuaternionicTensorPrefixNorm
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks
import ClassicalFPP.SectionFiveQuaternionicOrdinaryPrefixVector

/-! The original compact norm bound for every actual inducing quotient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Every original compact type of row (xi,zeta) admitting a nonzero map
to the actual inducing coefficient has norm at least that of (0,lambda).
No prefix inequality or tensor decomposition is assumed. -/
theorem quaternionicResidualOrdinaryHom_cost_minimum
    (δ : CompactType A₀) (ξ : Weight (s + m)) (ζ lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s ξ ζ))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * m + 1) :
    letI := c δ
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      (D).cost (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ≤
        (D).cost (originalQuaternionicRowWeight (s + m) s ξ ζ) := by
  letI := c δ
  letI := (Z lam).coaction
  intro f hf
  let hd := originalQuaternionic_compactType_product_decomposition_all_ranks (s + m) s δ
  let τ := hd.choose
  let η := hd.choose_spec.choose
  have hprod := hd.choose_spec.choose_spec
  have hex := quaternionicResidualOrdinaryHom_prefix_vector s m τ η δ hprod lam f hf
  let u := hex.choose
  have hu := hex.choose_spec
  have hb : ∀ i, lam i ≤ 2 * ((s + m) - s) + 1 := by
    simpa only [Nat.add_sub_cancel_left] using hbound
  exact originalQuaternionic_tensor_prefix_cost_minimum (s + m) s (by omega)
    τ η δ hprod ξ ζ lam hδ hlam hb u hu.1 hu.2

end ClassicalFPP.SectionFive
