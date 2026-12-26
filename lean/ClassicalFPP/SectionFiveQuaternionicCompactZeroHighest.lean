import ClassicalFPP.HighestWeightZero
import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible

/-! The zero-highest-weight original compact symplectic factor is rationally trivial. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- Zero highest weight gives a one-dimensional factor on which every original
complex compact point acts trivially. -/
theorem originalCompactType_zero_highest_trivial (n : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (hτ : OriginalCompactTypeHighest n τ 0) :
    ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] ℂ,
      ∀ (p : (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) →ₐ[ℂ] ℂ)
        (w : Fin τ.dim → ℂ), e (atPoint p τ.action w) = e w := by
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)
  letI := τ.action
  let d := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
    (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
    (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI := originalCompactType_symplecticIrreducible (n + 1) τ
  obtain ⟨v, hv⟩ := hτ
  obtain ⟨_, _, H, _, _, hreg, hpos⟩ := exists_minusculePositiveAlgebra n
  rw [hpos] at hv
  obtain ⟨e, _, he⟩ := exists_linearEquiv_of_highestWeight_zero _ H hreg v hv
  letI : TauCeti.Comodule ℂ B ℂ := trivial
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv (n + 1)).toLinearEquiv.symm
  have ht (D : AlgebraicGroupLieAlgebra ℂ B) (a : ℂ) : lieAction ℂ D a = 0 := by
    change LinearMap.tensorComponent (tangentFunctional B D) (a ⊗ₜ[ℂ] (1 : B)) = 0
    have h1 : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = (0 : ℂ)
      simp
    rw [LinearMap.tensorComponent_tmul, h1, zero_smul]
  have hf (D : AlgebraicGroupLieAlgebra ℂ B) (w : Fin τ.dim → ℂ) :
      e (lieAction (Fin τ.dim → ℂ) D w) = lieAction ℂ D (e w) := by
    rw [ht]
    have hh := he (quaternionicCompactDefiningLieEquiv (n + 1) D) w
    change e (lieAction (Fin τ.dim → ℂ)
      ((quaternionicCompactDefiningLieEquiv (n + 1)).symm
        (quaternionicCompactDefiningLieEquiv (n + 1) D)) w) = 0 at hh
    simpa only [LieEquiv.symm_apply_apply] using hh
  have hc := colinear_of_lieIntertwining_of_connected
    (quaternionicCompactAlgebraicPointsSeparate (n + 1))
    (quaternionicCompactCoordinate_connected (n + 1)) e.toLinearMap hf
  refine ⟨e, ?_⟩
  intro p w
  have hh := (atPoint_natural p e.toLinearMap hc w).symm
  change e (atPoint p τ.action w) =
    LinearMap.tensorComponent p.toLinearMap (e w ⊗ₜ[ℂ] (1 : B)) at hh
  simpa only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul] using hh

end ClassicalFPP.SectionFive
