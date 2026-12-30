import AlgebraicFPP.AngularRealization
import AlgebraicFPP.PairNormalization
import ClassicalFPP.SectionNineExtension

/-! The extension whose reflection preserves the invariant form. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} {W : CompactWeightData P} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {μ τ : Fin N → ℕ}


open Rows RationalComodule
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A) l}
  (R : S.Presentation) {γ : PairConjugation S} {Z : HC.{0} R.pair}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ} {D : SpectralData Λ a κ}
  {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

local notation "E" => ambientPresentation P ha



/-- A bijective restriction identifies the two forms. Normalization on
the full orthogonal isotypic space then supplies the positive vector. -/
theorem extension_indefinite
    (σ : RationalRepresentation A V) (T : OrthogonalTypes R σ N)
    (j : (E).K →* R.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hr : ∀ τ, Admissible N τ →
    ∃ c : RationalRepresentation A₀ (Fin (T.label τ).dim → ℂ),
      (E).action c = (R.action (T.label τ).action).comp j)
    (hm : Admissible N μ)
    (hl : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap ((E).action δ.action)
    ((R.action (T.label μ).action).comp j), f.toLinearMap ≠ 0 →
      W.IsLowestJoint (E) X.obj.toJointRepresentation δ)
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (realization : Angular.Realized W ha X F) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter)
    (e : Representation.Equiv ((R.action σ).comp j) (isotropyRepresentation (E) W))
    (parity : κ → Bool) (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (G : (inCoordinates R Z).InvariantHermitianForm γ)
    (hH : HermitianOn (P := P) (E) X H)
    (hJ : Function.Bijective J)
    (hg : ∀ v w, G.toForm v w = H (J v) (J w))
    (K : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K.complexPoints k) = K.complexPoints k)
    (hμ : (T.label μ).Occurs (inCoordinates R Z).coaction)
    (transfer : ∀ B : (inCoordinates R Z).InvariantHermitianForm γ, B.toForm.Nondegenerate →
      (∃ u ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm u u).re) →
      ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
        IndexComparison R Z B (T.label τ) (D.factor k)) :
    IndefiniteOn H (ABPTV.firstLevel (E) W X) := by
  obtain ⟨hs,hc⟩ := realization.stages hX ξ hχ
  have hn : G.toForm.Nondegenerate := by
    constructor
    · intro v hv
      apply hJ.1
      rw [map_zero]
      apply hH.2.2.1
      intro w
      obtain ⟨u,rfl⟩ := hJ.2 w
      exact (hg v u).symm.trans (hv u)
    · intro v hv
      apply hJ.1
      rw [map_zero]
      apply hH.2.2.2
      intro w
      obtain ⟨u,rfl⟩ := hJ.2 w
      exact (hg u v).symm.trans (hv u)
  obtain ⟨B,hB,hsign,hp⟩ := normalized_pair K hreal G hn (T.label μ) hμ
  have ht := transfer B hB hp
  rw [← inCoordinates_isotypic] at hp
  obtain ⟨v,hv,hpv⟩ := hp
  obtain ⟨H',h',he⟩ : ∃ H' : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ,
      (H' = H ∨ H' = -H) ∧ ∀ u, (B.toForm u u).re = (H' (J u) (J u)).re := by
    rcases hsign with h|h
    · exact ⟨H,Or.inl rfl,fun u ↦ by rw [h,hg]⟩
    exact ⟨-H,Or.inr rfl,fun u ↦ by simp only [h,LinearMap.neg_apply,hg]⟩
  apply indefinite_of_normalized h'
  exact real_extension R ha X σ T j J H' hr hm hl ⟨v,hv,(he v) ▸ hpv⟩
    F hX hi hs hno ξ hout hc e parity orders B ht he

end ClassicalFPP.SectionNine
