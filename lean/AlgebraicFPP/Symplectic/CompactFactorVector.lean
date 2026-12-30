import AlgebraicFPP.Symplectic.CompactFactorDifferential
import ClassicalFPP.ProductTensorEigenvectors

/-! Retaining the second compact factor while changing the first. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree.CompactFactors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))

/-- The equations on the second factor of a nonzero tensor are
satisfied simultaneously on a nonzero vector in that factor. -/
theorem second_vector {θ : LeviCompactType B} {δ : CompactType A₁} {σ : CompactType A₂}
    (h : Differential φ θ δ σ) (v : Fin θ.dim → ℂ) (hv : v ≠ 0) :
    ∃ w : Fin σ.dim → ℂ, w ≠ 0 ∧
      ∀ X (a : ℂ), first φ X = 0 → tangent θ.action X v = a • v →
        tangent σ.action (second φ X) w = a • w := by
  let V := Fin δ.dim → ℂ
  let W := Fin σ.dim → ℂ
  letI : Nontrivial V := δ.simple.1
  letI : Nontrivial W := σ.simple.1
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨t,rfl⟩ := hF.2 v
  have ht : t ≠ 0 := fun h ↦ hv ((congrArg F h).trans (map_zero _))
  let D := AlgebraicGroupLieAlgebra ℂ B
  let I := {p : D × ℂ // first φ p.1 = 0 ∧ tangent θ.action p.1 (F t) = p.2 • F t}
  let op : I → Module.End ℂ W := fun p ↦ tangent σ.action (second φ p.val.1)
  let χ : I → ℂ := fun p ↦ p.val.2
  have hmap (p : I) (s : V ⊗[ℂ] W) :
      tangent θ.action p.val.1 (F s) =
        F (TensorProduct.map LinearMap.id (op p) s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [he,p.property.1,map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,
        zero_add,TensorProduct.map_tmul,LinearMap.id_apply] <;> rfl
  have hs (p : I) : TensorProduct.map LinearMap.id (op p) t = χ p • t := by
    apply hF.1
    rw [← hmap,map_smul]
    exact p.property.2
  have hx := exists_externalTensor_commonEigenvector_iff
    (fun e : Empty ↦ (e.elim : Module.End ℂ V)) op (fun e : Empty ↦ (e.elim : ℂ)) χ
  obtain ⟨_,w,hw,hh⟩ := hx.mp ⟨t,ht,fun e ↦ e.elim,hs⟩
  exact ⟨w,hw,fun X a hX hV ↦ hh ⟨(X,a),hX,hV⟩⟩

/-- A tensor of two nonzero vectors is a simultaneous eigenvector
for every tangent operator for which the two factors are eigenvectors. -/
theorem assemble {δ : CompactType A₁} {σ : CompactType A₂}
    {U : CompactType (A₁ ⊗[ℝ] A₂)} (hU : IsRationalProductCompactType δ σ U)
    (v : Fin δ.dim → ℂ) (hv : v ≠ 0) (w : Fin σ.dim → ℂ) (hw : w ≠ 0) :
    ∃ u : Fin U.dim → ℂ, u ≠ 0 ∧
      ∀ X (a b : ℂ), tangent δ.action (first φ X) v = a • v →
        tangent σ.action (second φ X) w = b • w →
        tangent (productLeviCompactType φ U).action X u = (a + b) • u := by
  obtain ⟨F,hF,he⟩ := differential_of_product φ hU
  refine ⟨F (v ⊗ₜ[ℂ] w),?_,?_⟩
  · intro h
    have hz : v ⊗ₜ[ℂ] w = 0 := hF.1 (h.trans (map_zero F).symm)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    let q : (Fin σ.dim → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
    have hq := congrArg (fun t : (Fin δ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ) ↦
      LinearMap.tensorComponent q t) hz
    change LinearMap.tensorComponent q (v ⊗ₜ[ℂ] w) = LinearMap.tensorComponent q 0 at hq
    rw [LinearMap.tensorComponent_tmul,map_zero] at hq
    exact smul_ne_zero hi hv hq
  intro X a b ha hb
  rw [he,ha,hb,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    ← add_smul,map_smul]

end ClassicalFPP.SectionThree.CompactFactors
