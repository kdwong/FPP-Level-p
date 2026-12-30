import SharedGK.Modules.Basic
import AlgebraicFPP.OppositeTensorSpectrum
import AlgebraicFPP.DualPlaneSpectrum
import ClassicalFPP.SectionSevenConstituent

/-! Angular eigenvalues of compact tensor constituents, using the differential of the rational coaction. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
set_option quotPrecheck false
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

open TauCeti.Comodule

theorem angularGenerator_tensor (b : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W)
    (p : Pl n) (q : Pl c) (x : V) (y : W) :
    letI := a
    letI := b
    angularGenerator D (tensor ℂ (ℂ ⊗[ℝ] A) V W) p q (x ⊗ₜ[ℂ] y) =
      angularGenerator D a p q x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] angularGenerator D b p q y := by
  letI := a
  letI := b
  have h (i) : infinitesimal (tensor ℂ (ℂ ⊗[ℝ] A) V W) (D i) (x ⊗ₜ[ℂ] y) =
      infinitesimal a (D i) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] infinitesimal b (D i) y :=
    differential_tensor (D i) x y
  simp only [angularGenerator_apply,h,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    TensorProduct.add_tmul,TensorProduct.tmul_add,smul_add]
  abel

def HasLineWeights (τ : CompactType A) : Prop :=
  ∀ (p : Pl n) (q : Pl c) (z : ℂ) (v : Fin τ.dim → ℂ), v ≠ 0 →
    angularGenerator D τ.action p q v = z • v → LineAngular z

theorem hasLineWeights_of_angular {τ : CompactType A}
    (hs : ∀ (p : Pl n) (q : Pl c),
      EigenSpanning (-(angularGenerator D τ.action p q).dualMap) SpinAngular) :
    HasLineWeights D τ := by
  intro p q z v hv he
  have h := ((hs p q).on_vector hv he).line.negative
  rwa [neg_neg] at h

theorem hasLineWeights_of_tensor [FiniteDimensional ℂ V]
    {σ τ : CompactType A}
    (hr : ∀ (p : Pl n) (q : Pl c),
      EigenSpanning (-(angularGenerator D a p q).dualMap) VectorAngular)
    (hs : ∀ (p : Pl n) (q : Pl c),
      EigenSpanning (-(angularGenerator D σ.action p q).dualMap) SpinAngular)
    (ho : τ.Occurs (compactTensor a σ)) :
    HasLineWeights D τ := by
  intro p q z v hv he
  let d := compactTensor a σ
  letI := τ.action
  letI := d
  obtain ⟨f,hf⟩ := ho
  have hn : f v ≠ 0 := fun hz ↦ hv (simple_hom_injective τ.action d τ.simple.2 f hf
    (hz.trans (map_zero f).symm))
  have hd : angularGenerator D d p q (f v) = z • f v := by
    have h (i : SpinPlanes n c) :
        infinitesimal d (D i) (f v) = f (infinitesimal τ.action (D i) v) :=
      differential_natural (D i) f v
    rw [angularGenerator_apply,h,h,← map_add,← map_smul,← angularGenerator_apply,he,map_smul]
  have h : EigenSpanning (-(angularGenerator D d p q).dualMap) LineAngular :=
    (hr p q).dual_tensor (hs p q) (angularGenerator_tensor D a σ.action p q)
      (fun _ _ ↦ lineAngular_add)
  have h' := (h.on_vector hn hd).negative
  rwa [neg_neg] at h'

theorem HasLineWeights.bound {D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
    {τ : CompactType A} (h : HasLineWeights D τ) (p : Pl n) (q : Pl c)
    (z : ℂ) (v : Fin τ.dim → ℂ) (hv : v ≠ 0)
    (he : angularGenerator D τ.action p q v = z • v) :
    ∃ k : ℤ, z = k ∧ |k| ≤ 2 := by
  obtain ⟨k,hk,rfl⟩ := h p q z v hv he
  exact ⟨k,rfl,hk.bound⟩

end ClassicalFPP.SectionSeven.Axes
