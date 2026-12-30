import ClassicalFPP.SectionFourReorderedCoefficient
import ClassicalFPP.SectionFourPrescribedRegularity

/-! Changing the order of equal exponents. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a

variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (u : Lemma47SplitBlock R j b → ℝ) (hu : ∀ i, 0 < u i) (hf : Function.Injective u)

local notation "x" => lemma47SplitAxis I e d

variable (a : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
  (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates)
  (S : Finset (Fin b)) (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "Z" => lemma47SplitInducingCoefficient e d hd he a k hk H
local notation "τ" v:max => (plateauTrivialLineParameters S t ((v : Ray).val : ℂ))

set_option allowUnsafeReducibility true in
attribute [local irreducible] NormalizedData.parameterFunctor lemma47SplitInducingCoefficient

include ht in
/-- Two grades refining the same real order can differ only on the
walls of parameter zero. In particular the standard representations
are isomorphic at every point, including the initial parameter. -/
theorem ordered_standard_equivalence
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hZ : DiscreteSplitFibre x (L x) (res x) LieHom.id Z)
    (h₁ : PrescribedRayOrder e d S t) (h₂ : PrescribedRayOrder e u S t) (v : Ray) :
    Nonempty (lemma47SplitStandardModule e d hd he a k hk H (τ v) ≅
      lemma47SplitStandardModule e u hu hf a k hk H (τ v)) := by
  let G := {r : J → ℝ // (∀ i, 0 < r i) ∧ Function.Injective r}
  let g (r : G) := lemma47SplitAxis I e r.val
  let M (r : G) := lemma47SplitInducingCoefficient e r.val r.property.1 r.property.2 a k hk H
  have hm (r : G) := reordered_inducing_coefficient e d hd he r.val r.property.1 r.property.2 H a k hk
  have hχ (r : G) (w₀ : Ray) :
      SplitExponent (D := fullLeviFibre (g r) (M r)) (lemma47SplitNormalizedData (g r))
        (lemma47SplitDeterminantParameters (g r) r.val (τ w₀)) (prescribedSplitExponent e S t w₀) := by
    rw [← lemma47AssociatedDeterminantParameters_original e r.val]
    exact splitAxis_associated_exponent e r.val r.property.1 r.property.2 (g r)
      (fun _ _ ↦ Iff.rfl) (M r) _ (plateauTrivialLineParameters_real S t ht w₀.val)
  let D : SplitFlagSeries (fullLeviFibre x Z) g (prescribedSplitExponent e S t) :=
    { coeff := fun r ↦ fullLeviFibre (g r) (M r)
      fibre := fun r ↦ (hm r).choose
      same := fun r ↦ (hm r).choose_spec
      induction := fun r ↦ lemma47SplitNormalizedData (g r)
      ordinary := fun r ↦ fullLeviFibre_induction (g r) (M r)
      character := fun w₀ r ↦ lemma47SplitDeterminantParameters (g r) r.val (τ w₀)
      exponent := fun w₀ r ↦ hχ r w₀ }
  obtain ⟨K⟩ := hIntegrals D
    (lemma47SplitCompactComplexRestriction_surjective x)
    (fun r ↦ SplitFibre.Discrete.transport (d := g r) (U := M r) hZ (hm r).choose (hm r).choose_spec)
  let p : G := ⟨d, hd, he⟩
  let q : G := ⟨u, hu, hf⟩
  exact ⟨K.family.exchangeIso v p q
    (K.forward v p q fun i j hij _ ↦ le_of_not_gt fun h ↦ hij.not_ge (h₁.fine v j i h).le)
    (K.forward v q p fun i j hij _ ↦ le_of_not_gt fun h ↦ hij.not_ge (h₂.fine v j i h).le)⟩

end ClassicalFPP.SectionFour
