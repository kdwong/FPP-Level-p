import ClassicalFPP.FixedHermitianPolynomialInertia
import ClassicalFPP.RationalCompactForms
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.IsotypicRestriction

noncomputable section

open WithConv
open scoped TensorProduct Polynomial

namespace ClassicalFPP.RationalComodule

open ClassicalFPP

variable {B U V K : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [Uco : TauCeti.Comodule ℂ B U] [Vco : TauCeti.Comodule ℂ B V]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (hc : ∀ a : B, Continuous fun k ↦ (ε k).ofConv a)
  (hs : Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤)

local notation "W" => LinearMap.range (evaluation (A := B) («U» := U) (V := V))

include hε hc hs

/-- The restriction to a full simple isotypic space is nondegenerate when
a separating compact real group preserves the nondegenerate form. -/
theorem rationalIsotypic_nondegenerate_of_compactPoints
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hbs : b.IsSymm)
    (hinv : ∀ k v w, b (atPoint (ε k).ofConv Vco v) (atPoint (ε k).ofConv Vco w) = b v w) :
    (b.domRestrict₁₂ (W) (W)).Nondegenerate := by
  let ρ := (pointRepresentation Vco).comp ε
  let δ := (pointRepresentation Uco).comp ε
  let : Representation.IsSemisimpleRepresentation ρ :=
    restriction_semisimple ε hε (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) Vco
  let : Representation.IsIrreducible δ := restriction_irreducible ε hε Uco hs
  have he : isotypic δ ρ = W := restriction_isotypic ε hε Uco Vco
  rw [← he]
  obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc Uco
  exact isotypic_nondegenerate_of_positive_reference δ ρ p hp hpos hpinv b hb hbs hinv

/-- A nondegenerate invariant polynomial Hermitian family has constant
inertia on each full compact isotypic space of finite multiplicity. -/
theorem rationalIsotypic_inertia_eq_of_realPolynomial
    [Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U V)]
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (r : T → ℝ) (hr : Continuous r) (H : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsym : ∀ t, (H t).IsSymm) (hnd : ∀ t, (H t).Nondegenerate)
    (hinv : ∀ t k v w, H t (atPoint (ε k).ofConv Vco v) (atPoint (ε k).ofConv Vco w) = H t v w)
    (hpoly : ∀ v w, ∃ p : ℝ[X], ∀ t, p.eval (r t) = (H t v w).re) (s t : T) :
    let Q (u : T) := (hermitianRealPart ((H u).domRestrict₁₂ (W) (W))).toQuadraticMap
    sigPos (Q s) = sigPos (Q t) ∧ sigNeg (Q s) = sigNeg (Q t) := by
  let : FiniteDimensional ℂ (W) := Module.Finite.range _
  let : Module ℝ (W) := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (W) := IsScalarTower.restrictScalars ℝ ℂ _
  apply hermitian_inertia_eq_of_realPolynomial r hr
    (fun u ↦ (H u).domRestrict₁₂ (W) (W)) (fun u ↦ (hsym u).domRestrict _)
    (fun u ↦ rationalIsotypic_nondegenerate_of_compactPoints ε hε hc hs
      (H u) (hnd u) (hsym u) (hinv u)) (fun v w ↦ hpoly v.val w.val) s t

end ClassicalFPP.RationalComodule
