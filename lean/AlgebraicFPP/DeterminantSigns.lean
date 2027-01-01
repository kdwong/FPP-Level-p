import SharedGK.Modules.Basic
import AlgebraicFPP.DeterminantExtension
import AlgebraicFPP.RealPartitionPlanes

/-! Simultaneous transport of the prescribed positive type and an arbitrary
negative neighbor under the determinant. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open ABPTV Rows TypeBD.Matrices
variable {A l W : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  {N : ℕ} (T : OrthogonalTypes R σ N) {μ : Fin N → ℕ}

/-- Every compact type has a preimage by determinant twist in the same
orthogonal labeling. -/
theorem determinant_preimage (h : ExhaustiveLabels R T.label) (θ : CompactType A) :
    ∃ θ' : CompactType A, Nonempty (Twisted T.det (R.action θ'.action) (R.action θ.action)) := by
  obtain ⟨ν,hν,⟨e⟩⟩ := h θ
  have d := T.twist _ hν.complemented
  rw [hν.complement_twice] at d
  refine ⟨T.label (complement ν),⟨⟨d.e.trans e.toLinearEquiv,?_⟩⟩⟩
  intro k v
  simp only [LinearEquiv.trans_apply,d.relation,map_smul]
  exact congrArg (T.det k • ·) (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' k) (d.e v))

/-- A positive vector at the given type yields a positive vector on the
twist. A negative vector at any tensor neighbor of the twisted type yields
a negative vector at a tensor neighbor of the original type. -/
theorem determinant_signs (hm : Admissible N μ) (h : ExhaustiveLabels R T.label)
    (hs : ∀ k, T.det k * T.det k = 1)
    {Γ : PairConjugation P} (Y Z : HC.{0} R.pair)
    (D : (inCoordinates R Y).InvariantHermitianForm Γ)
    (B : (inCoordinates R Z).InvariantHermitianForm Γ)
    (t : Twisted T.det Y.obj.compactAction Z.obj.compactAction)
    (ht : ∀ v w, D.toForm v w = B.toForm (t.e v) (t.e w))
    (hp : ∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) :
    (T.label (complement μ)).Occurs (inCoordinates R Y).coaction ∧
    (∃ v ∈ (T.label (complement μ)).isotypic (inCoordinates R Y).coaction,
      0 < (D.toForm v v).re) ∧
    ((∃ θ, TensorNeighbor σ (T.label (complement μ)) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Y).coaction, (D.toForm v v).re < 0) →
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (B.toForm v v).re < 0) := by
  obtain ⟨v,hv,hpos⟩ := hp
  rw [← inCoordinates_isotypic] at hv
  have hv' : t.e.symm v ∈ (T.label (complement μ)).isotypic (inCoordinates R Y).coaction := by
    rw [← inCoordinates_isotypic]
    exact Twisted.pull_isotypic ((T.twist μ hm).reverseSign hs) t hv
  have hp' : 0 < (D.toForm (t.e.symm v) (t.e.symm v)).re := by
    rw [ht,t.e.apply_symm_apply]
    exact hpos
  refine ⟨?_,⟨_,hv',hp'⟩,?_⟩
  · by_contra hn
    rw [CompactType.isotypic_eq_bot_of_absent _ _ hn,Submodule.mem_bot] at hv'
    rw [hv'] at hp'
    simp at hp'
  rintro ⟨θ,hθ,w,hw,hw'⟩
  obtain ⟨θ',⟨d⟩⟩ := determinant_preimage R T h θ
  refine ⟨θ',?_,t.e w,?_,?_⟩
  · rw [tensorNeighbor_iff R] at hθ ⊢
    exact Twisted.occurrence (T.twist μ hm) d (R.action σ) hθ
  · rw [← inCoordinates_isotypic] at hw ⊢
    exact Twisted.pull_isotypic d (t.reverseSign hs) hw
  · rwa [ht] at hw'

end ClassicalFPP.SectionNine
