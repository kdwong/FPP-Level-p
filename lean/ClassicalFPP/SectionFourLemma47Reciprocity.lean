import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.SectionFourCompactPointSeparation
import ClassicalFPP.RationalCompactPairModule

/-! Frobenius reciprocity for the enlarged split flag parabolic. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
  TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (d : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "K" => originalSymplecticCartanPair n
local notation "P" => lemma47SplitParabolicPair d
local notation "p" => lemma47OriginalSplitParabolicLie n d
local notation "M" => lemma47SplitLeviPair d
local notation "N" => lemma47SplitNormalizedData d

local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ g := isKilling_complexification

/-- Each vector in the intersection of the parabolic and the ambient
compact tangent algebras is a tangent vector of the compact stabilizer. -/
theorem lemma47SplitParabolic_tangent_intersection (x : (p))
    (hx : x.val ∈ (K).k) : x ∈ (P).inclusion.range := by
  have hk : x.val ∈ (K).inclusion.range := by
    rw [show (K).inclusion.range = (K).k from (K).range_eq_fixed]
    exact hx
  have hQ : x.val ∈ (lemma47SplitAmbientPair d).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    exact ⟨hk, x.property⟩
  obtain ⟨D, hD⟩ := hQ
  refine ⟨D, Subtype.ext ?_⟩
  exact hD

/-- Evaluation at the identity gives Frobenius reciprocity for the
actual normalized split flag parabolic. -/
theorem lemma47SplitParameterEvaluation_bijective
    (χ : PairCharacter (N).parabolicData.parabolicPair)
    (Z : PairModule (M)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    Function.Bijective ((N).parameterEvaluationCompactHom (K).preservesBracket χ Z c) := by
  have hs : (p).toSubmodule ⊔ (K).inclusion.range.toSubmodule = ⊤ :=
    lemma47_original_parabolic_compact_tangent_span n d
  refine ⟨(N).parameterEvaluationCompactHom_injective (K).preservesBracket χ Z hs c, ?_⟩
  let hA := compactCoordinateAlgebraicPointsSeparate n
  let X := (K).compactRationalModule hA c
  have hspan : (p).toSubmodule ⊔ (K).k.toSubmodule = ⊤ := by
    rw [← show (K).inclusion.range = (K).k from (K).range_eq_fixed]
    exact hs
  exact (N).parameterEvaluationCompactHom_surjective_of_tangent_intersection (K).preservesBracket χ Z
    (K).k ((K).compactLiePair hA) X ((K).compactLiePair_inclusion hA)
    ((K).compactLiePair_adjoint hA) (K).adjoint_differential hspan
    (lemma47SplitParabolic_tangent_intersection d)


/-- With a continuous inducing parameter trivial on the compact
stabilizer, the compact multiplicity in normalized induction is the
dimension of the intertwiner space to the original inducing module. -/
theorem lemma47SplitParameterEvaluation_finrank
    (χ : PairCharacter (N).parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : PairModule (M)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    letI := c
    letI : TauCeti.Comodule ℂ B V :=
      Corestrict (lemma47SplitCompactComplexRestriction d).toCoalgHom
    let S := ((N).parameterFunctor χ (K).preservesBracket).obj Z
    letI := S.coaction
    letI := Z.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A V S.V) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B V Z.V) := by
  let _ := c
  let _ : TauCeti.Comodule ℂ B V :=
    Corestrict (lemma47SplitCompactComplexRestriction d).toCoalgHom
  let S := ((N).parameterFunctor χ (K).preservesBracket).obj Z
  let W := pairCharacterTwist χ ((N).inflationFunctor.obj Z)
  let _ := S.coaction
  let _ := W.coaction
  let f : TauCeti.Comodule.Hom ℂ A V S.V →ₗ[ℂ] TauCeti.Comodule.Hom ℂ B V W.V :=
    (N).parameterEvaluationCompactHom (K).preservesBracket χ Z c
  have hBij : Function.Bijective f := lemma47SplitParameterEvaluation_bijective d χ Z c
  have hc : W.coaction = Z.coaction :=
    (N).parameterFibre_coaction_eq χ Z hχ
  let dim (δ : TauCeti.Comodule ℂ B Z.V) : ℕ :=
    letI := δ
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B V Z.V)
  have he : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A V S.V) = dim W.coaction :=
    (LinearEquiv.ofBijective f hBij).finrank_eq
  exact he.trans (congrArg dim hc)

end ClassicalFPP.SectionFour
