import AlgebraicFPP.Symplectic.QuaternionicInnerProjection
import AlgebraicFPP.Symplectic.QuaternionicSkew
import AlgebraicFPP.Symplectic.EvaluationTrace
import AlgebraicFPP.Symplectic.LocalBicone
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation
import ClassicalFPP.OrdinaryCompactMultiplicityFinite

/-! The zero-parameter induction in the coarse Levi is unitarizable and
admissible. Each finite-dimensional subspace lies in a finite sum of
irreducible summands. -/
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

/-- Every finite inducing coefficient has finite compact multiplicities
when the parabolic and the compact Lie algebra span the ambient Lie algebra. -/
private theorem admissible_twisted_induction
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (ψ : PairCharacter L)
    (Z : Representations.{0} L) (hZ : Module.Finite ℂ Z.V)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    ((N.parameterFunctor χ hP).obj (pairCharacterTwist ψ Z)).CompactAdmissible := by
  intro V _ _ _ ρ
  let W := pairCharacterTwist ψ Z
  letI : Module.Finite ℂ W.V := hZ
  exact N.parameterEvaluation_compactHom_finite hP χ W ρ
    (N.parameterEvaluationCompactHom_injective hP χ W hspan ρ)

/-- At zero parameter the compact integral of the inducing form is
invariant, since its infinitesimal variation is the parabolic trace. -/
private theorem unitarizable_zero_parameter
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (Γ : PairConjugation P)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (u : K →* WithConv (A →ₐ[ℂ] ℂ)) (hc : ∀ a, Continuous fun k ↦ (u k).ofConv a)
    (hs : SeparatingPointFamily fun k ↦ (u k).ofConv)
    (hf : ∀ k, Γ.coordinate.point (u k) = u k)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (htc : Nonempty (TraceCoordinates P N.parabolicData.parabolic))
    (hproj : Function.Surjective N.parabolicData.projection)
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ N.parabolicData.parabolic, Γ.lie U ∈ N.parabolicData.parabolic)
    (hχ : ∀ U, χ.differential U = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hb : b.IsSymm) (hpos : ∀ z ≠ 0, 0 < (b z z).re)
    (ha : ∀ (U V : N.parabolicData.parabolic), Γ.lie U.val = V.val → ∀ x y,
      b (Z.action (N.parabolicData.projection V) x) y +
        b x (Z.action (N.parabolicData.projection U) y) = 0) :
    ((N.parameterFunctor χ hP).obj Z).IsUnitarizable Γ := by
  obtain ⟨t⟩ := htc
  obtain ⟨Λ, h₁, _, ht, hr, hp⟩ := exists_positive_compact_integral Γ.coordinate u hc hs hf
  exact unitarizable_of_parabolic_trace ((N.parameterFunctor χ hP).obj Z) Γ
    u hs hf Λ h₁ ht hr hp (N.parameterEvaluation hP χ Z) b hb hpos
    (N.parameterEvaluation_orbit_separating_of_points hP Z χ u hs hspan)
    N.parabolicData.parabolic t (N.zero_parameter_evaluation_trace Γ hP χ Z hproj hl hq hχ b ha)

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

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


variable (c : Fin s → ℝ) (J : QuaternionicOrdinaryCoarseStage s m c)
local notation "C" => quaternionicResidualOrdinaryLevi s m c
local notation "Kc" => quaternionicResidualOrdinaryLeviPair s m c
local notation "Bc" => quaternionicResidualOrdinaryCompactCoordinates s m c
local notation "p" => J.inner.parabolicData.parabolic
local notation "π" => J.inner.parabolicData.projection
local notation "Γc" => ordinaryLeviPairConjugation s m c
local notation "ΓL" => ordinaryLeviPairConjugation s m d
local notation "R" t:max => quaternionicResidualOrdinarySplitLeviElement s m t
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "χ" => J.zeroCharacter

private local instance : CommRing Bc := inferInstance
private local instance : Algebra ℂ Bc := inferInstance
private local instance : Module ℂ Bc := Algebra.toModule
private local instance : HopfAlgebra ℂ Bc := inferInstance

open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

local notation "R[" t "]" => quaternionicCompactCoordinateAlgebra t
local notation "K[" t "]" => points ℝ (Spec (CommRingCat.of R[t])) ℝ

private local instance (t : ℕ) : TopologicalSpace K[t] :=
  realPointsTopology (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : IsTopologicalGroup K[t] :=
  realPoints_isTopologicalGroup («G» := Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : T2Space K[t] :=
  realPoints_t2Space (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : CompactSpace K[t] :=
  compactSpace_quaternionicCompactRealPoints t


variable (lam : Fin s → ℕ)
local notation "Z" => quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0
local notation "T₀" => quaternionicCoarseZeroInduction s m c J lam
local notation "ev" => J.inner.parameterEvaluation J.coarse_bracket (χ) (Z)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicCoarseZeroInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

set_option maxHeartbeats 1500000 in
private theorem quaternionic_zero_skew :
    ∃ b : (Z).V →ₗ⋆[ℂ] (Z).V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ Y : L, ∀ v w, b ((Z).action ((ΓL).lie Y) v) w + b v ((Z).action Y w) = 0 := by
  refine (quaternionic_normalized_skew s m lam 0).elim fun b hb ↦ ?_
  refine ⟨b, hb.1, hb.2.1, fun Y v w ↦ ?_⟩
  exact (congrArg (fun x : Fin s → ℝ ↦
    b ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action
      ((ΓL).lie Y) v) w + b v ((Z).action Y w))
    (show (0 : Fin s → ℝ) = -0 from (neg_zero).symm)).trans (hb.2.2 Y v w)

set_option maxHeartbeats 1500000 in
private theorem projected_zero_skew :
    ∃ b : (Z).V →ₗ⋆[ℂ] (Z).V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ U V : p, (Γc).lie U.val = V.val → ∀ x y,
        b ((Z).action (π V) x) y + b x ((Z).action (π U) y) = 0 := by
  refine (quaternionic_zero_skew s m lam).elim fun b hb ↦ ?_
  refine ⟨b, hb.1, hb.2.1, fun U V h x y ↦ ?_⟩
  exact (congrArg (fun W : L ↦ b ((Z).action W x) y + b x ((Z).action (π U) y))
    (inner_projection_conjugate s m c J U V h).symm).trans (hb.2.2 (π U) x y)

set_option maxHeartbeats 2200000 in
theorem quaternionic_coarse_zero_unitarizable
    (hspan : (p).toSubmodule ⊔ (Kc).inclusion.range.toSubmodule = ⊤) :
    (T₀).IsUnitarizable (Γc) := by
  refine (quaternionic_ordinary_stabilizer s m c).elim fun T hT ↦ ?_
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.isCompact
  refine hT.2.elim fun u hu ↦ ?_
  refine (projected_zero_skew s m c J lam).elim fun b hb ↦ ?_
  exact unitarizable_zero_parameter J.inner (Γc) J.coarse_bracket (χ) (Z)
    u hu.1 hu.2.1 hu.2.2 hspan (inner_traceCoordinates s m c J hspan)
    (inner_projection_surjective s m c J) (ordinaryLevi_trace_ad s m d)
    (inner_parabolic_conjugate s m c J) J.zeroCharacter_differential b hb.1 hb.2.1 hb.2.2

theorem quaternionic_coarse_zero_admissible
    (hspan : (p).toSubmodule ⊔ (Kc).inclusion.range.toSubmodule = ⊤) :
    (T₀).CompactAdmissible :=
  admissible_twisted_induction J.inner J.coarse_bracket (χ)
    (quaternionicResidualOrdinaryLeviParameters s m lam 0)
    (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    (quaternionicResidualOrdinarySymmetricCoefficient_finite s m lam) hspan

theorem quaternionic_coarse_zero_locally_finite
    (hspan : (p).toSubmodule ⊔ (Kc).inclusion.range.toSubmodule = ⊤) :
    (T₀).LocallyFiniteSum :=
  Representations.locallyFiniteSum_of_unitary (inferInstance : (Kc).Presentation).separates
    (quaternionic_coarse_zero_unitarizable s m c J lam hspan)
    (quaternionic_coarse_zero_admissible s m c J lam hspan)

end ClassicalFPP.SectionFive
