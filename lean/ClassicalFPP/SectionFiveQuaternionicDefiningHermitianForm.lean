import ClassicalFPP.SectionFiveQuaternionicCompactHermitianForm
import ClassicalFPP.SectionFiveQuaternionicDefiningBlockEquiv

/-! The positive defining form in the prescribed two-block symplectic coordinates. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "g" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "F" => (Fin (r + r) → ℂ)
local notation "E" => (Fin r ⊕ Fin r → ℂ)

private local instance flatDefiningLieRing : LieRingModule g F :=
  LieRingModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance flatDefiningLieModule : LieModule ℂ g F :=
  LieModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance blockDefiningLieRing : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance blockDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- The original positive defining form, transported through the established
block equivalence, has the prescribed symplectic matrix adjoints. -/
theorem originalDefiningBlock_exists_positive_adjoint_form :
    ∃ q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ, q.IsSymm ∧
      (∀ X : g, ∀ u v : E, q ⁅X, u⁆ v = q u ⁅compactSymplecticAdjoint X, v⁆) ∧
      ∀ u : E, u ≠ 0 → 0 < (q u u).re := by
  obtain ⟨p, hs, ha, hp⟩ := quaternionicCompact_exists_positive_adjoint_form r
    (quaternionicCompactDefiningRepresentation r)
  let e := originalDefiningBlockLieEquiv r
  let q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ (p (e.symm u)).comp e.symm.toLinearMap
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        change p (e.symm (u + v)) (e.symm w) =
          p (e.symm u) (e.symm w) + p (e.symm v) (e.symm w)
        have he : e.symm (u + v) = e.symm u + e.symm v := e.symm.map_add u v
        exact (congrArg (fun z : F ↦ p z (e.symm w)) he).trans
          (LinearMap.congr_fun (p.map_add (e.symm u) (e.symm v)) (e.symm w))
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro w
        change p (e.symm (c • u)) (e.symm w) =
          (starRingEnd ℂ) c • p (e.symm u) (e.symm w)
        have he : e.symm (c • u) = c • e.symm u := e.symm.map_smul c u
        exact (congrArg (fun z : F ↦ p z (e.symm w)) he).trans
          (LinearMap.congr_fun (p.map_smulₛₗ c (e.symm u)) (e.symm w)) }
  refine ⟨q, ⟨fun u v ↦ hs.eq (e.symm u) (e.symm v)⟩, ?_, ?_⟩
  · intro X u v
    change p (e.symm ⁅X, u⁆) (e.symm v) = p (e.symm u) (e.symm ⁅compactSymplecticAdjoint X, v⁆)
    have hu : e.symm ⁅X, u⁆ = ⁅X, e.symm u⁆ := e.symm.map_lie X u
    have hv : e.symm ⁅compactSymplecticAdjoint X, v⁆ = ⁅compactSymplecticAdjoint X, e.symm v⁆ :=
      e.symm.map_lie (compactSymplecticAdjoint X) v
    exact (congrArg (fun z : F ↦ p z (e.symm v)) hu).trans
      ((ha X (e.symm u) (e.symm v)).trans
        (congrArg (p (e.symm u)) hv).symm)
  · intro u hu
    exact hp (e.symm u) (fun hz ↦ hu (e.symm.injective (hz.trans e.symm.map_zero.symm)))

end ClassicalFPP.SectionFive
