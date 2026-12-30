import ClassicalFPP.SectionNineParity
import ClassicalFPP.SectionNineTwist
import ClassicalFPP.SectionNineFactorIndex

/-! From Okada's rule for the second symmetric power to the traceless
square, and from a determinant twist to the given lowest type. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open Rows ABPTV
variable {A l W : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  [AddCommGroup W] [Module ℂ W] (σ : RationalRepresentation A W)
  {n : ℕ} {μ τ ξ : Fin n → ℕ}

include R in
theorem tensorNeighbor_iff (μ τ : CompactType A) :
    TensorNeighbor σ μ τ ↔
      ∃ f : (R.action τ.action).IntertwiningMap ((R.action μ.action).tprod (R.action σ)),
        f.toLinearMap ≠ 0 := by
  let _ := μ.action
  let _ := τ.action
  let _ := σ
  let c := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) W
  have he : R.action c = (R.action μ.action).tprod (R.action σ) := by
    apply MonoidHom.ext
    intro k
    apply TensorProduct.ext'
    intro v w
    change R.action c k (v ⊗ₜ[ℂ] w) = R.action μ.action k v ⊗ₜ[ℂ] R.action σ k w
    rw [R.action_apply,R.action_apply,R.action_apply]
    exact RationalComodule.atPoint_tensor (R.point k) μ.action σ v w
  rw [← he]
  exact ⟨fun ⟨f,hf⟩ ↦ ⟨R.homEquiv τ.action c f,hf⟩,
    fun ⟨f,hf⟩ ↦ ⟨(R.homEquiv τ.action c).symm f,hf⟩⟩

/-- Orthogonal compact types, the determinant operation, and the
two-box part of the symmetric-power rule. The product representation
is the direct sum of the trace and the traceless part. -/
structure OrthogonalTypes (R : P.Presentation)
    (σ : RationalRepresentation A W) (n : ℕ) where
  label : (Fin n → ℕ) → CompactType A
  det : R.K →* ℂ
  twist (μ : Fin n → ℕ) : Admissible n μ →
    Twisted det (R.action (label μ).action) (R.action (label (complement μ)).action)
  distinct (μ τ : Fin n → ℕ) : Admissible n μ → Admissible n τ → τ ≠ μ →
    ∀ f : (R.action (label τ).action).IntertwiningMap (R.action (label μ).action),
      f.toLinearMap = 0
  pieri (μ τ ξ : Fin n → ℕ) : TwoBoxes n μ τ ξ →
    ∃ f : (R.action (label τ).action).IntertwiningMap
      ((R.action (label μ).action).prod ((R.action (label μ).action).tprod (R.action σ))),
      f.toLinearMap ≠ 0

namespace OrthogonalTypes
variable {R σ} (T : OrthogonalTypes R σ n)

theorem traceless (h : TwoBoxes n μ τ ξ) :
    TensorNeighbor σ (T.label μ) (T.label τ) := by
  obtain ⟨f,hf⟩ := T.pieri μ τ ξ h
  have hz := T.distinct μ τ h.source h.target h.different
    ((Representation.IntertwiningMap.fst ℂ _ _).comp f)
  rw [tensorNeighbor_iff R]
  refine ⟨(Representation.IntertwiningMap.snd ℂ _ _).comp f,fun h₀ ↦ hf ?_⟩
  exact LinearMap.ext fun v ↦ Prod.ext (LinearMap.congr_fun hz v) (LinearMap.congr_fun h₀ v)

theorem untwist (hm : Admissible n μ) (ht : Admissible n τ)
    (h : TensorNeighbor σ (T.label (complement μ)) (T.label (complement τ))) :
    TensorNeighbor σ (T.label μ) (T.label τ) := by
  rw [tensorNeighbor_iff R] at h ⊢
  exact Twisted.occurrence (T.twist μ hm) (T.twist τ ht) (R.action σ) h

theorem neighbor (hm : Admissible n μ) {F : Factor} {b : Bool} (h : RealChange μ F b τ) :
    TensorNeighbor σ (T.label μ) (T.label τ) := by
  rcases h.pieri hm with ⟨ξ,hξ⟩|⟨ρ,ξ,rfl,hξ⟩
  · exact T.traceless hξ
  apply T.untwist hm hξ.target.complemented
  rw [hξ.target.complement_twice]
  exact T.traceless hξ

end OrthogonalTypes
end ClassicalFPP.SectionNine
