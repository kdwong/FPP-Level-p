import SharedGK.Modules.Basic
import AlgebraicFPP.SpinEigenBasis
import AlgebraicFPP.AngularTensorSpectrum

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

/-- The simultaneous rotation is diagonalizable with weights in the
specified spin and vector sum. -/
def LineDecomposition (τ : CompactType A) : Prop :=
  ∀ (p : Pl n) (q : Pl c), EigenSpanning (angularGenerator D τ.action p q) LineAngular

theorem lineDecomposition_of_tensor [FiniteDimensional ℂ V]
    {σ τ : CompactType A}
    (hr : ∀ (p : Pl n) (q : Pl c),
      EigenSpanning (-(angularGenerator D a p q).dualMap) VectorAngular)
    (hs : ∀ (p : Pl n) (q : Pl c),
      EigenSpanning (-(angularGenerator D σ.action p q).dualMap) SpinAngular)
    (ho : τ.Occurs (compactTensor a σ)) :
    LineDecomposition D τ := by
  intro p q
  let d := compactTensor a σ
  letI := τ.action
  letI := d
  obtain ⟨f,hf⟩ := ho
  have hf' : Function.Injective f.toLinearMap := simple_hom_injective τ.action d τ.simple.2 f hf
  have hd (v : Fin τ.dim → ℂ) :
      angularGenerator D d p q (f v) = f (angularGenerator D τ.action p q v) := by
    have h (i : SpinPlanes n c) :
        infinitesimal d (D i) (f v) = f (infinitesimal τ.action (D i) v) :=
      differential_natural (D i) f v
    rw [angularGenerator_apply,h,h,← map_add,← map_smul,← angularGenerator_apply]
  have h : EigenSpanning (-(angularGenerator D d p q).dualMap) LineAngular :=
    (hr p q).dual_tensor (hs p q) (angularGenerator_tensor D a σ.action p q)
      (fun _ _ ↦ lineAngular_add)
  exact h.restrict f.toLinearMap hf' hd (fun _ h ↦ h.negative)

end ClassicalFPP.SectionSeven.Axes
