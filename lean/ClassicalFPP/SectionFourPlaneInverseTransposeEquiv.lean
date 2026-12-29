import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneInverseTranspose

/-! Inverse-transpose invariance of the original plane discrete series. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- Inverse transpose fixes the full orthogonal compact action, and the
corresponding twist of any original discrete-series plane is equivalent
to that plane. This equivalence concerns the derived action; a determinant
twist is consequently carried from exponent `t` to exponent `-t`. -/
theorem exists_planeOriginalInverseTransposeEquiv
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k) (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    ∃ e : Representation.Equiv ρ ρ,
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (v : D),
        e (planeUntwistedAction X v) =
          planeUntwistedAction (negativeTransposeLieEquiv 2 X) (e v) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let l := LieModule.toEnd ℂ planeLie D
  let σ := planeUntwistedAction (D := D)
  obtain ⟨e₀, he₀⟩ := exists_planeDiscreteGroupLieEquiv_of_lowest_circle ρ h k hk hlow
  let a₀ : Representation.Equiv (planeDiscreteCompactAction k (by omega)) ρ :=
    Representation.Equiv.mk e₀.toLinearEquiv (by
      intro g
      exact LinearMap.ext (he₀ g))
  have h₀ (X : Matrix (Fin 2) (Fin 2) ℂ) (v : planeDiscreteCarrier) :
      a₀ (planeUntwistedAction (D := planeDiscreteCarrier) X v) = σ X (a₀ v) := by
    exact e₀.map_lie (planeTracelessProjection X) v
  have hlowestOld : (∃ vp : D, vp ≠ 0 ∧ l planeH vp = (k : ℂ) • vp) ∧
      ∀ (a : ℤ), -(k : ℤ) < a → a < (k : ℤ) →
        ∀ d : D, l planeH d = (a : ℂ) • d → d = 0 := hlow
  have hModule := LieModule.compLieHom D planeInverseTransposeLieEquiv.toLieHom
  letI : LieRingModule planeLie D :=
    LieRingModule.compLieHom D planeInverseTransposeLieEquiv.toLieHom
  letI : LieModule ℂ planeLie D := hModule
  have hnew : planeUntwistedAction (D := D) =
      σ.comp (negativeTransposeLieEquiv 2).toLieHom := by
    ext X v
    change l (planeInverseTransposeLieEquiv (planeTracelessProjection X)) v =
      l (planeTracelessProjection (negativeTransposeLieEquiv 2 X)) v
    rw [planeTracelessProjection_inverseTranspose]
  have hHC : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) := by
    rw [hnew]
    exact planeOriginalCompactCompatibility_contragredient ρ σ h
  have hsimple : IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D := by
    rw [hnew, plane_jointActionAlgebra_inverseTranspose]
    infer_instance
  letI := hsimple
  have hlowest : HasLowestPlaneCircleWeight (D := D) k := by
    change (∃ vp : D, vp ≠ 0 ∧
      l (planeInverseTransposeLieEquiv planeH) vp = (k : ℂ) • vp) ∧
      ∀ (a : ℤ), -(k : ℤ) < a → a < (k : ℤ) →
        ∀ d : D, l (planeInverseTransposeLieEquiv planeH) d = (a : ℂ) • d → d = 0
    simpa only [planeInverseTransposeLieEquiv_H] using hlowestOld
  obtain ⟨e₁, he₁⟩ := exists_planeDiscreteGroupLieEquiv_of_lowest_circle ρ hHC k hk hlowest
  let a₁ : Representation.Equiv (planeDiscreteCompactAction k (by omega)) ρ :=
    Representation.Equiv.mk e₁.toLinearEquiv (by
      intro g
      exact LinearMap.ext (he₁ g))
  have h₁ (X : Matrix (Fin 2) (Fin 2) ℂ) (v : planeDiscreteCarrier) :
      a₁ (planeUntwistedAction (D := planeDiscreteCarrier) X v) =
        σ (negativeTransposeLieEquiv 2 X) (a₁ v) := by
    have he := e₁.map_lie (planeTracelessProjection X) v
    change a₁ (planeUntwistedAction (D := planeDiscreteCarrier) X v) =
      planeUntwistedAction (D := D) X (a₁ v) at he
    rw [hnew] at he
    exact he
  refine ⟨a₀.symm.trans a₁, ?_⟩
  intro X v
  obtain ⟨w, rfl⟩ := a₀.surjective v
  change a₁ (a₀.symm (σ X (a₀ w))) =
    σ (negativeTransposeLieEquiv 2 X) (a₁ (a₀.symm (a₀ w)))
  rw [← h₀, a₀.symm_apply_apply, a₀.symm_apply_apply]
  exact h₁ X w

end ClassicalFPP.SectionFour.RealPlane
