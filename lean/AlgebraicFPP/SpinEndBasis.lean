import SharedGK.Modules.Basic
import AlgebraicFPP.SpinEigenBasis
import AlgebraicFPP.SpinEndSpectrum

/-! The angular decomposition of each irreducible compact summand. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

open TauCeti.Comodule

def EndDecomposition (τ : CompactType A) : Prop :=
  ∀ p : Pl n, EigenSpanning (endGenerator D τ.action p) HalfAngular

theorem endDecomposition_of_tensor [FiniteDimensional ℂ V] {σ τ : CompactType A}
    (hr : ∀ (p : Pl n), EigenSpanning (-(endGenerator D a p).dualMap) (fun z ↦ z = 0))
    (hs : ∀ (p : Pl n), EigenSpanning (-(endGenerator D σ.action p).dualMap) HalfAngular)
    (ho : τ.Occurs (compactTensor a σ)) : EndDecomposition D τ := by
  intro p
  let d := compactTensor a σ
  letI := τ.action
  letI := d
  obtain ⟨f,hf⟩ := ho
  have hf' : Function.Injective f.toLinearMap := simple_hom_injective τ.action d τ.simple.2 f hf
  have hd (v : Fin τ.dim → ℂ) :
      endGenerator D d p (f v) = f (endGenerator D τ.action p v) := by
    have h : infinitesimal d (D (.inl p)) (f v) = f (infinitesimal τ.action (D (.inl p)) v) :=
      differential_natural (D (.inl p)) f v
    change Complex.I • infinitesimal d (D (.inl p)) (f v) = _
    rw [h,← map_smul] <;> rfl
  have h : EigenSpanning (-(endGenerator D d p).dualMap) HalfAngular :=
    (hr p).dual_tensor (hs p) (endGenerator_tensor D a σ.action p)
      (fun _ _ h₀ hx ↦ by rwa [h₀,zero_add])
  exact h.restrict f.toLinearMap hf' hd (fun _ h ↦ h.negative)

end ClassicalFPP.SectionSeven.Axes
