import AlgebraicFPP.Symplectic.AlgebraicJointIsotypic
import ClassicalFPP.ProductMultiplicityBounds
import ClassicalFPP.CompactTypeExistence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Admissibility of either factor of a joint exterior product. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ A₁ A₂ G H M V W : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Fixing a nonzero vector of one compact type in the first factor
embeds each isotypic space of the second factor into a finite joint
isotypic space. A separating group of points suffices. -/
theorem right_admissible [Nontrivial V]
    (c : RationalRepresentation A₀ M) (hadm : HasFiniteMultiplicities c)
    (d : RationalRepresentation A₁ V) (e : RationalRepresentation A₂ W)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (E : V ⊗[ℂ] W ≃ₗ[ℂ] M)
    (hE : ∀ k l v w, E (atPoint (ε₁ k).ofConv d v ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv e w) =
      atPoint (ε (k,l)).ofConv c (E (v ⊗ₜ[ℂ] w))) :
    HasFiniteMultiplicities e := by
  obtain ⟨τ,hτ⟩ := exists_occurring_compactType d
  letI := d
  letI := τ.action
  letI := e
  obtain ⟨f,hf⟩ := hτ
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let ρ := (pointRepresentation c).comp ε
  let δ := (pointRepresentation τ.action).comp ε₁
  let η := (pointRepresentation e).comp ε₂
  have one₁ (x : V) : atPoint (ε₁ 1).ofConv d x = x :=
    LinearMap.congr_fun (map_one ((pointRepresentation d).comp ε₁)) x
  have one₂ (x : W) : atPoint (ε₂ 1).ofConv e x = x :=
    LinearMap.congr_fun (map_one η) x
  let j : IntertwiningMap η (ρ.comp (MonoidHom.inr G H)) :=
    ⟨E.toLinearMap.comp (TensorProduct.mk ℂ V W (f v)),fun k ↦ LinearMap.ext fun w ↦ by
      have h := hE 1 k (f v) w
      rw [one₁] at h
      exact h⟩
  have hj : Function.Injective j := by
    obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    intro w t h
    have ht : f v ⊗ₜ[ℂ] w = f v ⊗ₜ[ℂ] t := E.injective h
    have he := congrArg (fun z ↦ (TensorProduct.lid ℂ W) (a.rTensor W z)) ht
    simpa only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,ha,one_smul] using he
  have hr : j.toLinearMap.range ≤ isotypic δ (ρ.comp (MonoidHom.inl G H)) := by
    rintro _ ⟨w,rfl⟩
    let F : IntertwiningMap δ (ρ.comp (MonoidHom.inl G H)) :=
      ⟨E.toLinearMap.comp (((TensorProduct.mk ℂ V W).flip w).comp f.toLinearMap),
        fun k ↦ LinearMap.ext fun u ↦ by
          have h := hE k 1 (f.toLinearMap u) w
          rw [one₂,atPoint_natural (ε₁ k).ofConv f.toLinearMap f.map_coact] at h
          exact h⟩
    exact ⟨F ⊗ₜ[ℂ] v,rfl⟩
  intro n σ _
  letI := σ
  let π := (pointRepresentation σ).comp ε₂
  letI : FiniteDimensional ℂ ↥(isotypic δ (ρ.comp (MonoidHom.inl G H)) ⊓
      isotypic π (ρ.comp (MonoidHom.inr G H))) := finite_joint c hadm ε hε δ π
  letI : Module.Finite ℂ (IntertwiningMap π η) :=
    finite_intertwining_of_joint_isotypic_embedding δ π ρ η j hj hr
  exact Module.Finite.equiv (restrictionHomEquiv ε₂ hε₂ σ e).symm

end ClassicalFPP.SectionFour.AlgebraicProduct
