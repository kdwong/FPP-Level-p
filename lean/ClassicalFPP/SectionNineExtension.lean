import ClassicalFPP.SectionNineBalanced
import ClassicalFPP.SectionNineRestrictedSigns
import ClassicalFPP.SectionNineRealTransfer
import ClassicalFPP.SectionNineQuaternionic
import ClassicalFPP.SectionNineBranching

/-! Extension to the general linear group, including the sign-changing case. -/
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


theorem real_reflection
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
    (hpos : ∃ u ∈ isotypic (R.action (T.label μ).action) Z.obj.compactAction,
    0 < (H (J u) (J u)).re)
    (r : R.K) (hsign : ∀ v, (H (J (Z.obj.compactAction r v))
      (J (Z.obj.compactAction r v))).re = -(H (J v) (J v)).re) :
    IndefiniteOn H (ABPTV.firstLevel (E) W X) := by
  exact restricted_reflection (E) W X (ρ := R.action (T.label μ).action)
    (ν := Z.obj.compactAction) (j := j) ha J H (hr μ hm) hl hpos r hsign

theorem real_extension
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
    (hpos : ∃ u ∈ isotypic (R.action (T.label μ).action) Z.obj.compactAction,
    0 < (H (J u) (J u)).re)
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val)
    (e : Representation.Equiv ((R.action σ).comp j) (isotropyRepresentation (E) W))
    (parity : κ → Bool) (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (G : (inCoordinates R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
      IndexComparison R Z G (T.label τ) (D.factor k))
    (hg : ∀ v, (G.toForm v v).re = (H (J v) (J v)).re) :
    IndefiniteOn H (ABPTV.firstLevel (E) W X) := by
  obtain ⟨k,i,hgap⟩ := F.violating_of_outside ha X hX hi hs hno ξ hout hc
  obtain ⟨τ,hτ,hne,v,hv,hneg⟩ :=
    real_transfer_at R σ (D := D) T hm G parity orders transfer k i hgap
  rw [← inCoordinates_isotypic] at hv
  let := compact_irreducible R (T.label τ)
  exact restricted_signs (E) W X (π := R.action (T.label τ).action)
    (ρ := R.action (T.label μ).action) (σ := R.action σ) (ν := Z.obj.compactAction) (j := j)
    ha J H (hr μ hm) hl hpos (hr τ (hτ.admissible hm)) e
    ((tensorNeighbor_iff R σ (T.label μ) (T.label τ)).mp hne)
    ⟨v,hv,(hg v).symm.trans_lt hneg⟩


end ClassicalFPP.SectionNine
