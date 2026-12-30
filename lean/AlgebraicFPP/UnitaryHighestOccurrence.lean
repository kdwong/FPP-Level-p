import AlgebraicFPP.Symplectic.UnitaryHighestUnique
import ClassicalFPP.ComoduleHomCongr
import AlgebraicFPP.UnitaryPacketMultiplicity

/-! Invariance of compact occurrence and multiplicity one under the choice of a highest-weight realization. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates

open TauCeti.Comodule

variable {A V : Type} [CommRing A] [HopfAlgebra ℝ A] [AddCommGroup V] [Module ℂ V]
  {τ σ : CompactType A} {ρ : RationalRepresentation A V}

theorem CompactTypesEquivalent.occurs (h : CompactTypesEquivalent τ σ)
    (ho : σ.Occurs ρ) : τ.Occurs ρ := by
  letI := τ.action
  letI := σ.action
  letI := ρ
  obtain ⟨e,he⟩ := h
  let a : Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) (Fin σ.dim → ℂ) :=
    ⟨e.toLinearMap,he.symm⟩
  obtain ⟨f,hf⟩ := ho
  refine ⟨f.comp a,fun hz ↦ hf ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact LinearMap.congr_fun hz y

theorem CompactTypesEquivalent.once (h : CompactTypesEquivalent τ σ)
    (ho : σ.OccursOnce ρ) : τ.OccursOnce ρ := by
  letI := τ.action
  letI := σ.action
  letI := ρ
  obtain ⟨e,he⟩ := h
  let L := linearEquivComoduleHomCongr (B := ℂ ⊗[ℝ] A) e (LinearEquiv.refl ℂ V)
    he.symm (by simp)
  exact L.finrank_eq.trans ho

end UnitaryMatrixCoordinates

end ClassicalFPP
