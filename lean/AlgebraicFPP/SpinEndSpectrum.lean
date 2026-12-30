import SharedGK.Modules.Basic
import AlgebraicFPP.AngularTensorSpectrum

/-! The compact differential at the short root. In the split odd case only the longer row rotates. -/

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

open SpinClifford CliffordAlgebra

def endGenerator (p : Pl n) : End ℂ V :=
  Complex.I • infinitesimal a (D (.inl p))

theorem DualPlaneType.end_spectrum
    {D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
    {a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {σ : Representation ℂ (spinProduct n c) W}
    {T : SpinPlanes n c → End ℂ W} (h : DualPlaneType D a σ) (ht : PlaneDerivative σ T)
    {p : Pl n} {P : ℂ → Prop} (hs : EigenSpanning (Complex.I • T (.inl p)) P) :
    EigenSpanning (-(endGenerator D a p).dualMap) P := by
  obtain ⟨e,he⟩ := h.differential ht
  refine hs.transport e ?_
  intro x
  apply LinearMap.ext
  intro v
  change -(e x (Complex.I • infinitesimal a (D (.inl p)) v)) =
    e (Complex.I • T (.inl p) x) v
  rw [map_smul,map_smul,he]
  exact (smul_neg Complex.I ((e x) (infinitesimal a (D (.inl p)) v))).symm

theorem spin_end_spectrum
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W) (z w : ℂ)
    (p : Pl n) :
    EigenSpanning (Complex.I • spinPairGenerator F G z w (.inl p)) HalfAngular := by
  refine EigenSpanning.half ?_ ⟨1,by norm_num,by norm_num⟩ ⟨-1,by norm_num,by norm_num⟩
  intro x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,spinPairGenerator_square,
    smul_smul,Complex.I_mul_I,neg_one_smul]
  module

theorem vector_end_spectrum (p : Pl n) :
    EigenSpanning (Complex.I • secondGenerator (n := n) (c := c) definingGenerator (.inl p))
      (fun z ↦ z = 0) := by
  intro l h
  apply LinearMap.ext
  intro x
  exact h x 0 (by simp [secondGenerator]) rfl

theorem endGenerator_tensor (b : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) (p : Pl n) (x : V) (y : W) :
    letI := a
    letI := b
    endGenerator D (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) V W) p (x ⊗ₜ[ℂ] y) =
      endGenerator D a p x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] endGenerator D b p y := by
  letI := a
  letI := b
  have h : infinitesimal (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) V W) (D (.inl p)) (x ⊗ₜ[ℂ] y) =
      infinitesimal a (D (.inl p)) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] infinitesimal b (D (.inl p)) y :=
    differential_tensor (D (.inl p)) x y
  simp only [endGenerator,LinearMap.smul_apply,h,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,smul_add]

def HasEndWeights (τ : CompactType A) : Prop :=
  ∀ (p : Pl n) (z : ℂ) (v : Fin τ.dim → ℂ), v ≠ 0 →
    endGenerator D τ.action p v = z • v → HalfAngular z

theorem HalfAngular.negative {z : ℂ} (h : HalfAngular z) : HalfAngular (-z) := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨-j,by rwa [abs_neg],by rw [Int.cast_neg,neg_div]⟩

theorem hasEndWeights_of_tensor [FiniteDimensional ℂ V] {σ τ : CompactType A}
    (hr : ∀ (p : Pl n), EigenSpanning (-(endGenerator D a p).dualMap) (fun z ↦ z = 0))
    (hs : ∀ (p : Pl n), EigenSpanning (-(endGenerator D σ.action p).dualMap) HalfAngular)
    (ho : τ.Occurs (compactTensor a σ)) : HasEndWeights D τ := by
  intro p z v hv he
  let d := compactTensor a σ
  letI := τ.action
  letI := d
  obtain ⟨f,hf⟩ := ho
  have hn : f v ≠ 0 := fun hz ↦ hv (simple_hom_injective τ.action d τ.simple.2 f hf
    (hz.trans (map_zero f).symm))
  have hd : endGenerator D d p (f v) = z • f v := by
    have h : infinitesimal d (D (.inl p)) (f v) = f (infinitesimal τ.action (D (.inl p)) v) :=
      differential_natural (D (.inl p)) f v
    change Complex.I • infinitesimal d (D (.inl p)) (f v) = _
    rw [h,← map_smul]
    exact (congrArg f he).trans (f.map_smul _ _)
  have h : EigenSpanning (-(endGenerator D d p).dualMap) HalfAngular :=
    (hr p).dual_tensor (hs p) (endGenerator_tensor D a σ.action p)
      (fun _ _ h₀ hx ↦ by rwa [h₀,zero_add])
  have h' := (h.on_vector hn hd).negative
  rwa [neg_neg] at h'

end ClassicalFPP.SectionSeven.Axes
