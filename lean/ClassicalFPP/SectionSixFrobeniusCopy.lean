import ClassicalFPP.SectionSixCompactReciprocity
import ClassicalFPP.SectionSixFiniteTypes

/-! The full lowest isotypic summand under compact Frobenius reciprocity. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic

open Module
variable (χ : PairCharacter N.parabolicData.parabolicPair) (δ : CompactType A)
  {R : IntegralDatum} {z : ℂ} {U : Type} [AddCommGroup U] [Module ℂ U]
local notation "X" => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "ρ" => compactAt κ (X)
local notation "σ" => typeAt κ δ
local notation "HomU" => (σ).IntertwiningMap (ρ)
local notation "E" => N.parameterEvaluation P.preservesBracket χ Z

/-- The copy of the lowest type and its scalar evaluation in any
compact realization. At middle height the oriented coefficient is
taken on the prescribed signed constituent. -/
theorem frobenius_copy
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤) (hc : (χ.value : B) = 1)
    (F : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction))
    (W : IntegralDatum.HarmonicColumns F (inducingType N δ) z)
    (hf : 0 < R.f) (ho : Occurs (σ) (ρ))
    (ev : (X).V →ₗ[ℂ] U) (L : U ≃ₗ[ℂ] Z.V) (a : (ρ).Equiv (ρ))
    (hL : ∀ v, L (ev v) = (E) (a v)) :
    ∃ (G : R.HarmonicRestriction z (HomU) ℂ)
      (e : (σ).Equiv (isotypicSubrepresentation (σ) (ρ)).toRepresentation)
      (m : HomU) (f : Dual ℂ U), m ≠ 0 ∧ ∀ T,
        f (ev (e (W.vector T)).val) = G.extract (G.coefficient m T) := by
  let G := IntegralDatum.HarmonicColumns.restriction F W (compactCoefficient N Z κ χ δ)
    (compactCoefficient_injective N Z κ χ δ hsep hspan)
    (compactCoefficient_equivariant N Z κ χ δ hsep hc)
  obtain ⟨m₀, hm₀⟩ := ho
  let _ : Nontrivial (HomU) := ⟨m₀, 0, hm₀⟩
  let _ : Representation.IsIrreducible (σ) := restriction_irreducible κ hsep δ.action δ.simple
  obtain ⟨e, he⟩ := multiplicity_one_equiv (G.multiplicity_one hf) m₀ hm₀
  let m := a.toIntertwiningMap.comp m₀
  have hm : m ≠ 0 := by
    intro h
    apply hm₀
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change m₀ v = 0
    apply a.toLinearEquiv.injective
    exact (congrArg (fun j : HomU ↦ j v) h).trans (map_zero a.toLinearEquiv).symm
  refine ⟨G, e, m, (F.component 0).comp L.toLinearMap, hm, ?_⟩
  intro T
  change F.component 0 (L (ev (e (W.vector T)).val)) =
    F.component 0 ((E) (m (W.vector T)))
  rw [hL, he]
  rfl

end ClassicalFPP.SectionSix
