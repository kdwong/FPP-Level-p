import AlgebraicFPP.Symplectic.QuaternionicRealLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity

/-! Trace identities for the quaternionic ordinary parabolic. -/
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


local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

/-- The sum of the Levi and nilradical is defined over the reals. -/
theorem ordinaryParabolic_conjugate (X : G) (hX : X ∈ q) : σ X ∈ q := by
  obtain ⟨Y, Z, he⟩ := quaternionicResidualOrdinary_exists_split s m d ⟨X, hX⟩
  change X = Y.val + Z.val at he
  rw [he, map_add]
  exact (q).add_mem
    (adjointCentralizer_le_nonnegative H (ordinaryLevi_conjugate s m d _ Y.property))
    (quaternionicResidualOrdinaryRadical_le_parabolic s m d
      (quaternionicResidualOrdinaryRadical_conjugation s m d _ Z.property))

theorem ordinaryProjection_surjective : Function.Surjective (π) :=
  fun z ↦ ⟨⟨z.val, adjointCentralizer_le_nonnegative H z.property⟩,
    quaternionicResidualOrdinaryLeviProjection_left s m d z⟩

/-- The projection along the ordinary radical commutes with conjugation. -/
theorem ordinaryProjection_conjugate (X Y : q) (h : σ X.val = Y.val) :
    (ordinaryLeviPairConjugation s m d).lie (π X) = π Y := by
  let j (z : L) : q := ⟨z.val, adjointCentralizer_le_nonnegative H z.property⟩
  let Z := (ordinaryLeviPairConjugation s m d).lie (π X)
  have hx : (X - j (π X)).val ∈ quaternionicResidualOrdinaryRadical s m d := by
    apply (quaternionicResidualOrdinaryLeviProjection_kernel s m d _).mp
    rw [map_sub, show π (j (π X)) = π X from
      quaternionicResidualOrdinaryLeviProjection_left s m d _, sub_self]
  have hy := quaternionicResidualOrdinaryRadical_conjugation s m d _ hx
  change σ (X.val - (π X).val) ∈ quaternionicResidualOrdinaryRadical s m d at hy
  rw [map_sub, h] at hy
  have he := (quaternionicResidualOrdinaryLeviProjection_kernel s m d (Y - j Z)).mpr hy
  rw [map_sub, show π (j Z) = Z from
    quaternionicResidualOrdinaryLeviProjection_left s m d Z] at he
  exact (sub_eq_zero.mp he).symm

theorem ordinaryParabolic_compact_span :
    (q).toSubmodule ⊔ (P).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
  change (q).toSubmodule ⊔ (P).inclusion.range.toSubmodule = ⊤
  rw [(P).range_eq_fixed]
  exact quaternionicResidualOrdinaryParabolic_compact_sum s m d

theorem ordinaryParabolic_traceCoordinates :
    Nonempty (TraceCoordinates (P).pairCoordinates (q)) := by
  have htr (X : G) : LinearMap.trace ℂ G (ad ℂ G X) = 0 :=
    trace_eq_zero_of_bilinForm_skew (killingForm ℂ G)
      (IsKilling.killingForm_nondegenerate ℂ G) _ (LieModule.traceForm_apply_lie_apply' ℂ G G X)
  apply traceCoordinates_of_cartan (P) (P).pairCoordinates (q)
    (ordinaryParabolic_compact_span s m d) htr LieHom.id (fun _ _ h ↦ h)
  · intro X
    change X.val ∈ complexifiedLieSubalgebra (fixedLieSubalgebra (P).theta)
    rw [← (P).range_eq_fixed]
    exact X.property
  · intro X
    have hc : (Γ).lie X.val ∈ (P).pairCoordinates.inclusion.range := by
      obtain ⟨D, hD⟩ := X.property
      exact ⟨(Γ).coordinate.tangent D, ((Γ).inclusion D).symm.trans (congrArg (Γ).lie hD)⟩
    exact ⟨⟨_, hc⟩, rfl, ordinaryParabolic_conjugate s m d X.val⟩

theorem ordinary_relative_parabolic : (N).parabolicData.parabolic = q := rfl

theorem ordinary_relative_projection (X : (N).parabolicData.parabolic) :
    (N).parabolicData.projection X = π X := rfl

end ClassicalFPP.SectionFive
