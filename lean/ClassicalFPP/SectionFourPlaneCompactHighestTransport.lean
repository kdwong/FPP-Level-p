import ClassicalFPP.SectionFourPlaneCompactHighestDimension

/-! The differential on a compact subrepresentation of a symmetric power. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Smoothness of the action restricted to an invariant subspace. -/
noncomputable def planeRestrictedSmooth (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
    (Q : Subrepresentation R) :=
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  let hQ : Module.Finite ℂ Q.toSubmodule := inferInstance
  isSmoothFiniteRepresentation_of_injective_intertwining
    (G := planeCompactGroup) (W := Q.toSubmodule)
    (I := 𝓘(ℝ, planeCompactRealModel)) hS hQ R
    Q.toRepresentation hs Q.toSubmodule.subtype Subtype.val_injective (by
      intro g w
      rfl)

/-- The actual complexified group differential of a compact subrepresentation,
transported to the fixed orthogonal Lie algebra. -/
def planeRestrictedDifferential (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
    (Q : Subrepresentation R) : compactLie →ₗ[ℂ] Module.End ℂ Q.toSubmodule := by
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  let hQ : Module.Finite ℂ Q.toSubmodule := inferInstance
  have hinter : ∀ g (w : Q.toSubmodule),
      Q.toSubmodule.subtype (Q.toRepresentation g w) =
        R g (Q.toSubmodule.subtype w) := by
    intro g w
    rfl
  let hQs := isSmoothFiniteRepresentation_of_injective_intertwining
    (G := planeCompactGroup) (W := Q.toSubmodule)
    (I := 𝓘(ℝ, planeCompactRealModel)) hS hQ R
    Q.toRepresentation hs Q.toSubmodule.subtype Subtype.val_injective hinter
  exact (complexifiedFiniteRepresentationDifferential
    (K := planeCompactGroup) (V := Q.toSubmodule)
    (I := 𝓘(ℝ, planeCompactRealModel)) hQ Q.toRepresentation hQs).comp
    planeCompactLieEquiv.symm.toLinearMap

/-- The restricted orbit differential is the restriction of the ambient
orbit differential. -/
theorem planeRestrictedDifferential_val (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
    (Q : Subrepresentation R) (X : compactLie) (v : Q.toSubmodule) :
    ((planeRestrictedDifferential k R hS hs Q X) v).val =
      complexifiedFiniteRepresentationDifferential hS R hs
        (planeCompactLieEquiv.symm X) v.val := by
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  let hQ : Module.Finite ℂ Q.toSubmodule := inferInstance
  have hinter : ∀ g (w : Q.toSubmodule),
      Q.toSubmodule.subtype (Q.toRepresentation g w) =
        R g (Q.toSubmodule.subtype w) := by
    intro g w
    rfl
  let hQs := isSmoothFiniteRepresentation_of_injective_intertwining
    (G := planeCompactGroup) (W := Q.toSubmodule)
    (I := 𝓘(ℝ, planeCompactRealModel)) hS hQ R
    Q.toRepresentation hs Q.toSubmodule.subtype Subtype.val_injective hinter
  change (complexifiedFiniteRepresentationDifferential hQ Q.toRepresentation hQs
    (planeCompactLieEquiv.symm X) v).val = _
  exact complexifiedFiniteRepresentationDifferential_natural_of_intertwining
    (G := planeCompactGroup) (W := Q.toSubmodule)
    (I := 𝓘(ℝ, planeCompactRealModel)) hS hQ R Q.toRepresentation hs hQs
    Q.toSubmodule.subtype hinter (planeCompactLieEquiv.symm X) v

/-- The distinguished vector remains primitive under the differential of
the restricted compact-group action. -/
theorem planeSymmetricHighest_restricted_primitive (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
    (hR : ∀ g (x : Fin k → (Fin 3 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x))
    (Q : Subrepresentation R) (hmem : planeSymmetricHighest k ∈ Q.toSubmodule) :
    let v : Q.toSubmodule := ⟨planeSymmetricHighest k, hmem⟩
    v ≠ 0 ∧
      planeRestrictedDifferential k R hS hs Q cartanH v =
        (2 * (k : ℂ)) • v ∧
      planeRestrictedDifferential k R hS hs Q raisingE v = 0 := by
  let d := (complexifiedFiniteRepresentationLieHom hS R hs).comp
    planeCompactLieEquiv.symm.toLieHom
  letI : LieRingModule compactLie (Sym[ℂ]^k (Fin 3 → ℂ)) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ compactLie (Sym[ℂ]^k (Fin 3 → ℂ)) := LieModule.compLieHom _ d
  have P : compact_sl2.HasPrimitiveVectorWith (planeSymmetricHighest k)
      (2 * (k : ℂ)) := planeSymmetricHighest_primitive k R hR hS hs
  dsimp only
  constructor
  · intro hz
    exact planeSymmetricHighest_ne_zero k (congrArg Subtype.val hz)
  constructor
  · apply Subtype.ext
    rw [planeRestrictedDifferential_val]
    change ⁅cartanH, planeSymmetricHighest k⁆ =
      (2 * (k : ℂ)) • planeSymmetricHighest k
    exact P.lie_h
  · apply Subtype.ext
    rw [planeRestrictedDifferential_val]
    change ⁅raisingE, planeSymmetricHighest k⁆ = 0
    exact P.lie_e

end ClassicalFPP.SectionFour.RealPlane
