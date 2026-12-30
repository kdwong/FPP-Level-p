import AlgebraicFPP.Symplectic.QuaternionicSkew
import AlgebraicFPP.Symplectic.OppositeEvaluation
import AlgebraicFPP.Symplectic.OppositeIntegral
import AlgebraicFPP.Symplectic.FibrePointEquiv
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation

/-! Opposite-parameter pairing for the actual quaternionic standard modules. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 695000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open CompactMultiplicity

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
section OppositeParameters

open SectionFour

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P₀.pairCoordinates L) (Γ : PairConjugation P₀.pairCoordinates)
  (χ ψ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "q" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection
local notation "X" => (N.parameterFunctor χ P₀.preservesBracket).obj Z
local notation "oppositeMember" => (N.parameterFunctor ψ P₀.preservesBracket).obj Z

private theorem projected_skew (α β : PairCharacter L) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (U V V' : l) (a d : ℂ) (he : V' = V)
    (ha : a = α.differential U) (hd : d = β.differential V)
    (v w : Z.V)
    (h : b ((pairCharacterTwist β Z).action V' v) w +
        b v ((pairCharacterTwist α Z).action U w) = 0) :
    b (Z.action V v + d • v) w + b v (Z.action U w + a • w) = 0 := by
  rw [he, pairCharacterTwist_action, pairCharacterTwist_action] at h
  rwa [ha, hd]

private theorem pairing_at_parameters
    (hΓ : ∀ Z : g₀, Γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Z) = (1 : ℂ) ⊗ₜ[ℝ] Z)
    {K : Type} [Group K] (p : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (hΛ : ∃ Λ : A →ₗ[ℂ] ℂ, Λ 1 = 1 ∧
      (∀ k a, Λ (atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = Λ a) ∧
      (∀ a, Λ (Γ.coordinate.equiv a) = conj (Λ a)) ∧
       ∀ a ≠ 0, 0 < (Λ (Γ.coordinate.equiv a * a)).re)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hall : P₀.AllParameterEvaluations L N)
    (hspan : (q).toSubmodule ⊔ P₀.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (ht : Nonempty (TraceCoordinates P₀.pairCoordinates (q)))
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, Γ.lie U ∈ q)
    (ΓL : PairConjugation L)
    (hproj : ∀ U V : q, Γ.lie U.val = V.val → ΓL.lie (π₀ U) = π₀ V)
    (α β : PairCharacter L)
    (ha : ∀ U : q, χ.differential U = α.differential (π₀ U))
    (hd : ∀ V : q, ψ.differential V = β.differential (π₀ V))
    (hform : ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ Y : l, ∀ v w, b ((pairCharacterTwist β Z).action (ΓL.lie Y) v) w +
        b v ((pairCharacterTwist α Z).action Y w) = 0)
    : Nonempty (OrdinaryKnappSteinOppositePairing P₀.pairCoordinates p (X) (oppositeMember)) := by
  obtain ⟨t⟩ := ht
  obtain ⟨Λ, hone, htr, hreal, hpos⟩ := hΛ
  obtain ⟨b, hs, hb, hf⟩ := hform
  have hskew (U V : q) (hUV : Γ.lie U.val = V.val) (v w : Z.V) :=
    projected_skew Z α β b (π₀ U) (π₀ V) (ΓL.lie (π₀ U))
      (χ.differential U) (ψ.differential V) (hproj U V hUV) (ha U) (hd V)
      v w (hf (π₀ U) v w)
  obtain ⟨e, he⟩ := N.exists_parameterPointEquiv_of_fixed_fibre P₀.preservesBracket χ Z ψ p hχ hψ (@hall χ Z) (@hall ψ Z)
  exact oppositePairing_of_parabolic_trace (X) (oppositeMember) Γ hΓ p hsep hp Λ hone htr hreal hpos
    (N.parameterEvaluation P₀.preservesBracket χ Z) (N.parameterEvaluation P₀.preservesBracket ψ Z) b hs hb
    (N.parameterEvaluation_orbit_separating_of_points P₀.preservesBracket Z ψ p hsep hspan) e he (q) t
    (N.opposite_evaluation_trace Γ P₀.preservesBracket χ Z ψ hsurj hl hq b hskew)

end OppositeParameters

open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

local notation "R[" t "]" => quaternionicCompactCoordinateAlgebra t
local notation "K[" t "]" => points ℝ (Spec (CommRingCat.of R[t])) ℝ
private local instance pairingPointTopology (t : ℕ) : TopologicalSpace K[t] :=
  realPointsTopology (Spec (CommRingCat.of R[t]))
private local instance pairingPointGroup (t : ℕ) : IsTopologicalGroup K[t] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[t]))
private local instance pairingPointHausdorff (t : ℕ) : T2Space K[t] :=
  realPoints_t2Space (Spec (CommRingCat.of R[t]))
private local instance pairingPointCompact (t : ℕ) : CompactSpace K[t] :=
  compactSpace_quaternionicCompactRealPoints t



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
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation "δ" => ordinaryLeviCompactConjugation s m d

local notation "ΓL" => ordinaryLeviPairConjugation s m d
variable (lam : Fin s → ℕ)
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "η" t:max => quaternionicResidualOrdinaryLeviParameters s m lam t
local notation "W" t:max => quaternionicResidualOrdinaryNormalizedCoefficient s m lam t
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "χ" t:max => quaternionicResidualOrdinaryStandardParameters s m lam t
local notation "X" t:max => quaternionicResidualOrdinaryStandardModule s m lam t
local notation "ev" t:max => (N).parameterEvaluation (P).preservesBracket (χ t) (Z)

/-- The character in the standard module is pulled back from the
coefficient along the same Levi projection as the raw action. -/
private theorem ordinary_character_projection (x : Fin s → ℝ)
    (U : (N).parabolicData.parabolic) :
    (χ x).differential U = (η x).differential ((N).parabolicData.projection U) := by
  exact congrArg (fun φ : PairCharacter (N).parabolicData.parabolicPair ↦ φ.differential U)
    (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m lam x)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible]
  OrdinaryInduction.NormalizedData.parameterFunctor OrdinaryInduction.NormalizedData.parameterEvaluation

private theorem quaternionic_pair_real_on_tangent (Y : g₀) :
    (Γ).lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
  change σ ((1 : ℂ) ⊗ₜ[ℝ] Y) = _
  rw [complexificationConjugation_tmul, map_one]

set_option maxHeartbeats 350000
private abbrev quaternionic_pair_parameters (x : Fin s → ℝ) :=
  pairing_at_parameters («A₀» := A₀) («B» := B) («g₀» := g₀) (P₀ := P)
    («L» := M) (N) (Γ) (χ x) (χ (-x)) (Z)

private abbrev quaternionic_pair_integral (x : Fin s → ℝ) :=
  quaternionic_pair_parameters s m lam x
    (quaternionic_pair_real_on_tangent s m) (κ)
    (quaternionicCompactPair_real_points (s + m) s).1
    (quaternionicCompactPair_real_points (s + m) s).2 (quaternionic_product_integral s m)

set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.AllParameterEvaluations

private abbrev quaternionic_pair_reciprocity (x : Fin s → ℝ) :=
  quaternionic_pair_integral s m lam x
    (quaternionicResidualOrdinaryStandardParameters_value s m lam x)
    (quaternionicResidualOrdinaryStandardParameters_value s m lam (-x))
    (quaternionicResidualOrdinaryParameterEvaluation_bijective s m d)

private abbrev quaternionic_pair_parabolic (x : Fin s → ℝ) :=
  quaternionic_pair_reciprocity s m lam x
    (ordinaryParabolic_compact_span s m d) (ordinaryParabolic_traceCoordinates s m d)
    (ordinaryProjection_surjective s m d) (ordinaryLevi_trace_ad s m d)
    (ordinaryParabolic_conjugate s m d) (ΓL) (ordinaryProjection_conjugate s m d)

/-- Opposite standard modules have an invariant separating pairing.
The compact identification given by equality of the inducing evaluations
makes the pairing positive definite. -/
abbrev quaternionic_standard_opposite_pairing (x : Fin s → ℝ) :=
  quaternionic_pair_parabolic s m lam x
    (η x) (η (-x)) (ordinary_character_projection s m lam x)
    (ordinary_character_projection s m lam (-x)) (quaternionic_normalized_skew s m lam x)

end ClassicalFPP.SectionFive
