import ClassicalFPP.SectionFourPlaneCompactHighestTransport
import ClassicalFPP.SectionFourPlaneOriginalTransition

/-! A compact type supplied by the actual symmetric power, with the
primitive vector required by the real-plane transition. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual special orthogonal group has a smooth irreducible compact type
with a primitive vector of weight `2k` for the differentiated action. -/
theorem exists_planeCompactPrimitiveType (k : ℕ) :
    ∃ (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
      (Q : Subrepresentation R),
        IsSimpleOrder (Subrepresentation Q.toRepresentation) ∧
        Module.finrank ℂ Q.toSubmodule = 2 * k + 1 ∧
        ∃ v : Q.toSubmodule, v ≠ 0 ∧
          (∀ t : ℝ, Q.toRepresentation (planeCircleRotation t) v =
            (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) • v) ∧
          planeRestrictedDifferential k R hS hs Q cartanH v =
            (2 * (k : ℂ)) • v ∧
          planeRestrictedDifferential k R hS hs Q raisingE v = 0 := by
  obtain ⟨R, hS, hs, hR, Q, hQ, hdim, hmem⟩ :=
    exists_planeCompactHighestSubrepresentation_finrank k
  let v : Q.toSubmodule := ⟨planeSymmetricHighest k, hmem⟩
  have hv := planeSymmetricHighest_restricted_primitive k R hS hs hR Q hmem
  have hc (t : ℝ) : Q.toRepresentation (planeCircleRotation t) v =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) • v := by
    apply Subtype.ext
    exact planeSymmetricHighest_circle k R hR t
  exact ⟨R, hS, hs, Q, hQ, hdim, v, hv.1, hc, hv.2.1, hv.2.2⟩

/-- The restricted differential equations are precisely the primitive-vector
hypothesis for the actual compact-group differential used in the plane transition. -/
theorem planeCompactPrimitive_for_transition (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) hS R)
    (Q : Subrepresentation R) (v : Q.toSubmodule) (hv0 : v ≠ 0)
    (hvH : planeRestrictedDifferential k R hS hs Q cartanH v = (2 * (k : ℂ)) • v)
    (hvE : planeRestrictedDifferential k R hS hs Q raisingE v = 0) :
    letI : AddCommGroup Q.toSubmodule :=
      { (Submodule.addCommGroup Q.toSubmodule) with
        toAddCommMonoid := Submodule.addCommMonoid Q.toSubmodule }
    letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
    letI : Module.Finite ℂ Q.toSubmodule := inferInstance
    let τ := Q.toRepresentation
    let hτ := planeRestrictedSmooth k R hS hs Q
    letI : LieRingModule compactLie Q.toSubmodule :=
      LieRingModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie Q.toSubmodule :=
      LieModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
    compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)) := by
  letI : AddCommGroup Q.toSubmodule :=
    { (Submodule.addCommGroup Q.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid Q.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  letI : Module.Finite ℂ Q.toSubmodule := inferInstance
  let τ := Q.toRepresentation
  let hτ := planeRestrictedSmooth k R hS hs Q
  letI : LieRingModule compactLie Q.toSubmodule :=
    LieRingModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie Q.toSubmodule :=
    LieModule.compLieHom Q.toSubmodule (planeCompactDifferential τ hτ)
  exact ⟨hv0, hvH, hvE⟩

end ClassicalFPP.SectionFour.RealPlane
