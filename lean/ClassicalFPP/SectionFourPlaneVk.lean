import ClassicalFPP.SectionFourPlaneCompactHighestUniqueness

/-! A fixed representative of the irreducible special-orthogonal compact
type of dimension `2k+1` occurring in Lemma 4.9. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ClassicalFPP.SectionFour.RealPlane

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

/-- Data specifying the standard irreducible `SO(3)` representation of
dimension `2k+1` as a constituent of the `k`th symmetric power. -/
structure PlaneVkWitness (k : ℕ) where
  ambient : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ))
  finite : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ))
  smooth : IsSmoothFiniteRepresentation (I := Iₖ) finite ambient
  constituent : Subrepresentation ambient
  irreducible : IsSimpleOrder (Subrepresentation constituent.toRepresentation)
  dimension : Module.finrank ℂ constituent.toSubmodule = 2 * k + 1
  highest : constituent.toSubmodule
  highest_ne_zero : highest ≠ 0
  circle : ∀ t : ℝ,
    constituent.toRepresentation (planeCircleRotation t) highest =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) • highest
  cartan : planeRestrictedDifferential k ambient finite smooth constituent cartanH highest =
    (2 * (k : ℂ)) • highest
  raising : planeRestrictedDifferential k ambient finite smooth constituent raisingE highest = 0

/-- A representative of the paper's `V_k`, selected from the constructed
irreducible constituent of the actual symmetric-power representation. -/
def planeVkWitness (k : ℕ) : PlaneVkWitness k := by
  apply Classical.choice
  obtain ⟨R, hS, hs, Q, hQ, hdim, v, hv0, hc, hvH, hvE⟩ :=
    exists_planeCompactPrimitiveType k
  exact ⟨⟨R, hS, hs, Q, hQ, hdim, v, hv0, hc, hvH, hvE⟩⟩

/-- The fixed compact representation `V_k` of the original special
orthogonal group. -/
def planeVk (k : ℕ) :
    Representation ℂ planeCompactGroup (planeVkWitness k).constituent.toSubmodule :=
  (planeVkWitness k).constituent.toRepresentation

theorem planeVk_dimension (k : ℕ) :
    Module.finrank ℂ (planeVkWitness k).constituent.toSubmodule = 2 * k + 1 :=
  (planeVkWitness k).dimension

theorem planeVk_circle (k : ℕ) (t : ℝ) :
    planeVk k (planeCircleRotation t) (planeVkWitness k).highest =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) •
        (planeVkWitness k).highest :=
  (planeVkWitness k).circle t

/-- Every smooth irreducible representation of the original `SO(3)` of
dimension `2k+1` is isomorphic to the fixed representative `V_k`. -/
theorem planeVk_equiv_of_finrank {U : Type*}
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ planeCompactGroup U)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    [Representation.IsIrreducible τ] (k : ℕ)
    (hdim : Module.finrank ℂ U = 2 * k + 1) :
    ∃ f : U ≃ₗ[ℂ] (planeVkWitness k).constituent.toSubmodule,
      ∀ g x, f (τ g x) = planeVk k g (f x) := by
  let W := planeVkWitness k
  letI : AddCommGroup W.constituent.toSubmodule :=
    { (Submodule.addCommGroup W.constituent.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
  letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
  letI : IsSimpleOrder (Subrepresentation
      (W.constituent.toRepresentation :
        Representation ℂ planeCompactGroup W.constituent.toSubmodule)) :=
    W.irreducible
  let hW := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
  obtain ⟨u, Pu⟩ := planeCompact_existsPrimitive_of_finrank τ hτ k hdim
  have Pw := planeCompactPrimitive_for_transition k W.ambient W.finite
    W.smooth W.constituent W.highest W.highest_ne_zero W.cartan W.raising
  exact planeCompact_equiv_of_primitive τ hτ W.constituent.toRepresentation
    hW k u W.highest Pu Pw

end ClassicalFPP.SectionFour.RealPlane
