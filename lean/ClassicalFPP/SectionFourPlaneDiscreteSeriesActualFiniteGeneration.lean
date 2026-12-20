import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactDifferential
import ClassicalFPP.SectionFourPlaneDiscreteSeriesFiniteGeneration
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactAdmissibility

/-! Finite generation for the actual complexified plane Lie action. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤₂" =>
  GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.GeneralLinearGroup (Fin 2) ℝ)

/-- The two lowest weight vectors generate the entire two-string space under
the actual complexified plane Lie algebra. -/
theorem planeDiscreteActualLieAction_finitelyGenerated (k : ℕ) :
    IsFinitelyGeneratedLieAction (planeDiscreteActualLieAction k) := by
  letI : LieRingModule (ℂ ⊗[ℝ] 𝔤₂) planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteActualLieAction k)
  letI : LieModule ℂ (ℂ ⊗[ℝ] 𝔤₂) planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteActualLieAction k)
  let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤₂)
  letI : Module U planeDiscreteCarrier :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ (ℂ ⊗[ℝ] 𝔤₂)
      planeDiscreteCarrier
  letI : IsScalarTower ℂ U planeDiscreteCarrier :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule
      ℂ (ℂ ⊗[ℝ] 𝔤₂) planeDiscreteCarrier
  let S : Set planeDiscreteCarrier :=
    {planeDiscreteBasis true 0, planeDiscreteBasis false 0}
  let N := LieSubmodule.lieSpan ℂ (ℂ ⊗[ℝ] 𝔤₂) S
  have hact (X : ℂ ⊗[ℝ] 𝔤₂) (v : planeDiscreteCarrier) :
      ⁅X, v⁆ = planeDiscreteActualLieAction k X v := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply]
  have hp (n : ℕ) : planeDiscreteBasis true n ∈ N := by
    induction n with
    | zero => exact LieSubmodule.subset_lieSpan (Set.mem_insert _ _)
    | succ n ih =>
        have he : ⁅planeDiscreteActualE, planeDiscreteBasis true n⁆ ∈ N :=
          N.lie_mem ih
        simpa [hact] using he
  have hm (n : ℕ) : planeDiscreteBasis false n ∈ N := by
    induction n with
    | zero =>
        exact LieSubmodule.subset_lieSpan
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | succ n ih =>
        have hf : ⁅planeDiscreteActualF, planeDiscreteBasis false n⁆ ∈ N :=
          N.lie_mem ih
        simpa [hact] using hf
  have htop : N = ⊤ := by
    have hall (v : planeDiscreteCarrier) : v ∈ N := by
      induction v using Finsupp.induction_linear with
      | zero => exact N.zero_mem
      | add v w hv hw => exact N.add_mem hv hw
      | single i c =>
          rcases i with ⟨s, n⟩
          have hb : planeDiscreteBasis s n ∈ N := by
            cases s with
            | false => exact hm n
            | true => exact hp n
          simpa [planeDiscreteBasis] using N.smul_mem c hb
    exact top_unique (fun v _ => hall v)
  have hcompat (X : ℂ ⊗[ℝ] 𝔤₂) (v : planeDiscreteCarrier) :
      (UniversalEnvelopingAlgebra.ι ℂ X : U) • v = ⁅X, v⁆ :=
    TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul
      ℂ (ℂ ⊗[ℝ] 𝔤₂) planeDiscreteCarrier X v
  have hspan : Submodule.span U S = ⊤ := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan
      hcompat S]
    change (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hcompat) N = ⊤
    rw [htop]
    exact (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
      hcompat).map_top
  have hfinite : Module.Finite U (Submodule.span U S) :=
    Module.Finite.span_of_finite U (by simp [S])
  rw [hspan] at hfinite
  letI := hfinite
  have hV : Module.Finite U planeDiscreteCarrier :=
    Module.Finite.of_surjective (⊤ : Submodule U planeDiscreteCarrier).subtype
      (fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩)
  change Module.Finite U planeDiscreteCarrier
  exact hV

/-- The two-string action is a Harish--Chandra module for the original
orthogonal plane inside the real general linear group. -/
theorem planeDiscreteActualHarishChandra (k : ℕ) (hk : 0 < k) :
    IsHarishChandraModule
      (IG := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (IK := 𝓘(ℝ, planeOriginalPlaneCompactModel))
      planeOriginalPlaneCompact.subtype
      (planeDiscreteCompactAction k hk)
      (planeDiscreteActualLieAction k) := by
  refine ⟨contMDiff_typeAOrthogonal_subtype 0, ?_,
    planeDiscreteCompactAction_smoothLocallyFinite k hk,
    planeDiscreteCompactAction_admissible k hk, ?_, ?_,
    planeDiscreteActualLieAction_finitelyGenerated k⟩
  · have hi : Function.Injective
        (planeOriginalPlaneCompact.subtype : planeOriginalPlaneCompact →
          Matrix.GeneralLinearGroup (Fin 2) ℝ) := Subtype.val_injective
    rw [planeOriginalPlaneCompact.subtype.ker_eq_bot_iff.mpr hi]
    infer_instance
  · intro g Z v
    let A : (ℂ ⊗[ℝ] 𝔤₂) →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤₂) :=
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          (fun h : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
            planeOriginalPlaneCompact.subtype g * h *
              (planeOriginalPlaneCompact.subtype g)⁻¹) 1).toLinearMap
    have hAdj :
        complexifiedGroupAdjoint
          (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          planeOriginalPlaneCompact.subtype g Z = A Z := by
      induction Z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul z Y =>
          rw [complexifiedGroupAdjoint_tmul]
          simp only [A, TensorProduct.map_tmul, LinearMap.id_apply]
          congr 1
      | add Z W hZ hW => simp only [map_add, hZ, hW]
    have hc := planeDiscreteActualAction_covariant k hk g Z
    rw [hAdj] at hc
    convert congrArg (fun T : Module.End ℂ planeDiscreteCarrier => T v) hc using 1 <;>
      simp only [LinearMap.comp_apply, A] <;> rfl
  · intro S hS hs v X
    exact planeDiscreteCompactDifferential_finiteSubrepresentation k hk S hS hs v X

end ClassicalFPP.SectionFour.RealPlane
