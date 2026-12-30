import AlgebraicFPP.Symplectic.OppositeIntegral
import AlgebraicFPP.Symplectic.OppositeEvaluation
import AlgebraicFPP.Symplectic.FibrePointEquiv
import AlgebraicFPP.Symplectic.CompactHaar
import AlgebraicFPP.CompactRealization
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Opposite-parameter pairings for ordinary algebraic induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L) (K : CompactRealization A₀)

local notation "q" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection
local notation "κ" => K.complexPoints
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "ev" χ:max => (N.parameterEvaluation P.preservesBracket χ Z)

open CompactMultiplicity

variable (hr : P.AdjointDefinedOverReal)
local notation "Γ" => P.pairCoordinatesConjugation hr

/-- Opposite conjugate differentials give a separating mixed pairing,
normalized by a positive definite form on the common compact module.
The parabolic need not be part of a cohomological induction in stages. -/
theorem opposite_pairing_of_conjugate_differentials
    (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (t : TraceCoordinates P.pairCoordinates (q))
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, (Γ).lie U ∈ q)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (hskew : ∀ (U V : q), (Γ).lie U.val = V.val → ∀ x y,
      b (Z.action (π₀ V) x) y + b x (Z.action (π₀ U) y) = 0)
    (hop : ∀ (U V : q), (Γ).lie U.val = V.val →
      conj (ψ.differential V) = -χ.differential U) :
    Nonempty (SectionFive.OrdinaryKnappSteinOppositePairing P.pairCoordinates (κ) (I χ) (I ψ)) := by
  have hs' : (q).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hf (k : K.K) : (Γ).coordinate.point ((κ) k) = (κ) k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  obtain ⟨Λ, h1, _, htr, hreal, hpos⟩ :=
    exists_positive_compact_integral (Γ).coordinate (κ) K.regular K.separating hf
  obtain ⟨e, he⟩ := N.exists_parameterPointEquiv_of_fixed_fibre P.preservesBracket χ Z ψ
    (κ) hχ hψ
    (fun _ _ _ c ↦ P.ordinaryParameterEvaluation_bijective L N R.separates hspan hinter χ Z c)
    (fun _ _ _ c ↦ P.ordinaryParameterEvaluation_bijective L N R.separates hspan hinter ψ Z c)
  have hΓ (Y : g₀) : (Γ).lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
    change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) = _
    rw [complexificationConjugation_tmul, map_one]
  refine SectionFive.oppositePairing_of_parabolic_trace (I χ) (I ψ) (Γ) hΓ
    (κ) K.separating hf Λ h1 htr hreal hpos (ev χ) (ev ψ) b hs hb
    (N.parameterEvaluation_separating_compact_translates P.preservesBracket Z hs'
      (κ) K.separating ψ) e he (q) t ?_
  apply N.opposite_evaluation_trace (Γ) P.preservesBracket χ Z ψ hsurj hl hq b
  intro U V hUV x y
  simp only [map_add, map_smulₛₗ, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul]
  rw [add_add_add_comm, hskew U V hUV, zero_add, hop U V hUV, neg_mul, neg_add_cancel]

end ClassicalFPP.OrdinaryInduction.NormalizedData
