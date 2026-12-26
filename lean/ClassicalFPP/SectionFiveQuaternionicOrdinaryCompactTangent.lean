import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompact
import ClassicalFPP.RationalStabilizerTangent

/-! The tangent algebra of the actual ordinary compact inducing group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private theorem compactRestriction_range_eq
    {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g]
    (P₀ : PairCoordinates C g) (K₀ : PairCoordinates B g)
    (f : PairCoordinates.CompactRestriction P₀ K₀) (a : LieSubalgebra ℂ g)
    (hK : ∀ D, K₀.inclusion D ∈ a)
    (hlift : ∀ D, P₀.inclusion D ∈ a → ∃ E, f.tangent E = D) :
    K₀.inclusion.range = P₀.inclusion.range ⊓ a := by
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨⟨f.tangent D, (DFunLike.congr_fun f.inclusion_eq D).symm⟩, hK D⟩
  · rintro ⟨⟨D, rfl⟩, hx⟩
    obtain ⟨E, hE⟩ := hlift D hx
    exact ⟨E, (DFunLike.congr_fun f.inclusion_eq E).trans (congrArg P₀.inclusion hE)⟩

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- A compact tangent centralizing the split element lifts to the
actual compact stabilizer, by the Section 4 tangent-descent argument. -/
theorem quaternionicResidualOrdinaryCompactTangent_lift
    (D : AlgebraicGroupLieAlgebra ℂ A) (hD : ⁅(P).inclusion D, H⁆ = 0) :
    ∃ E : AlgebraicGroupLieAlgebra ℂ B, coordinateTangentMap r E = D :=
  exists_rationalStabilizer_tangent_lift r
    (quaternionicLieCentralizerRestriction_surjective (s + m) s H)
    (P).adjoint.coact H (quaternionicLieCentralizerRestriction_kernel (s + m) s H) D
    (((P).adjoint_differential D H).trans hD)

/-- The full compact inducing tangent is exactly the intersection of
the ordinary parabolic and the original compact tangent algebra. -/
theorem quaternionicResidualOrdinaryCompactTangent_range :
    (K).inclusion.range = (P).inclusion.range ⊓ q := by
  apply compactRestriction_range_eq (P).pairCoordinates K
    (quaternionicLieCentralizerRestrictionPair (s + m) s H) q
  · intro D
    have hq : (((Q).inclusion D : q) : G) = (K).inclusion D :=
      DFunLike.congr_fun (quaternionicResidualOrdinaryParabolicPair_inclusion s m d) D
    exact (congrArg (fun z : G ↦ z ∈ q) hq).mp ((Q).inclusion D).property
  · intro D hx
    have he : (P).inclusion.range = (P).k := (P).range_eq_fixed
    have hk : (P).inclusion D ∈ (P).k :=
      (congrArg (fun a : LieSubalgebra ℂ G ↦ (P).inclusion D ∈ a) he).mp ⟨D, rfl⟩
    have hz := (quaternionicResidualOrdinaryParabolic_compact_iff s m d _ hk).mp hx
    have hc : ⁅(P).inclusion D, H⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
    exact quaternionicResidualOrdinaryCompactTangent_lift s m d D hc

/-- The exact tangent-intersection assertion required by ordinary
compact Frobenius reciprocity holds for the actual quaternionic parabolic. -/
theorem quaternionicResidualOrdinaryParabolic_tangent_intersection
    (x : q) (hx : x.val ∈ (P).k) : x ∈ (Q).inclusion.range := by
  have he : (P).inclusion.range = (P).k := (P).range_eq_fixed
  have hk : x.val ∈ (P).inclusion.range :=
    (congrArg (fun a : LieSubalgebra ℂ G ↦ x.val ∈ a) he).mpr hx
  have hq : x.val ∈ (K).inclusion.range := by
    rw [quaternionicResidualOrdinaryCompactTangent_range s m d]
    exact ⟨hk, x.property⟩
  obtain ⟨D, hD⟩ := hq
  have hi : (((Q).inclusion D : q) : G) = (K).inclusion D :=
    DFunLike.congr_fun (quaternionicResidualOrdinaryParabolicPair_inclusion s m d) D
  exact ⟨D, Subtype.ext (hi.trans hD)⟩

end ClassicalFPP.SectionFive
