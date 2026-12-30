import ClassicalFPP.SectionNinePlaneEvaluation
import ClassicalFPP.SectionNineRealTransfer
import ClassicalFPP.SectionNineQuaternionic
import ClassicalFPP.SectionNineBranching

/-! The induced representation and a chosen summand on the derived group. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {W : CompactWeightData P} (L : BottomLayerCartan W Q) {m N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {μ τ : Fin N → ℕ}


open Rows TypeC TypeBD RationalComodule
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A) l}
  (R : S.Presentation) {γ : PairConjugation S} {Z : HC.{0} R.pair}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ} {D : SpectralData Λ a κ}
  {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

local notation "E" => ambientPresentation P ha

theorem real_induced
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val)
    (hN : N = (m+1)+(m+1)) (hn : m+1 ≤ N)
    (M : TypeBD.Matrices W (m+1) false) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hm : Admissible N μ) (hbal : evenCount μ = oddCount μ)
    (δ : CompactType A₀) (hδ : W.IsHighestWeight δ (weight M.q (row (restrictRow hn μ))))
    (hlow : W.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj) δ)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hpos : ∃ u ∈ δ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj), 0 < (H u u).re)
    (π : (Fin N → ℕ) → CompactType A) (parity : κ → Bool)
    (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (G : (inCoordinates R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
      IndexComparison R Z G (π τ) (D.factor k))
    (ι₀ : (E).K →* R.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp ι₀) X.obj.compactAction)
    (hg : ExtendedForm Z.obj.compactAction J.toLinearMap
      (fun v ↦ (G.toForm v v).re) (fun v ↦ (H v v).re))
    (hb : ∀ τ, Admissible N τ → Branches (E) ι₀ (R.action (π τ).action)
      (M.Constituent (restrictRow hn τ)))
    (heval : ∀ η : CompactType A₀, η.Occurs (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj) →
      M.PlaneEvaluation L (restrictRow hn μ) η) :
    IndefiniteOn H (ABPTV.firstLevel (E) W X) := by
  obtain ⟨k,i,hgap⟩ := F.violating_of_outside ha X hX hi hs hno ξ hout hc
  obtain ⟨τ,hτ⟩ := (orders k).change hm (Nat.zero_lt_of_lt i.isLt)
  have hneg := (transfer k τ hτ).negative i hgap
  rw [← inCoordinates_isotypic] at hneg
  obtain ⟨v,hv,hv₀⟩ := hg.negative hneg
  obtain ⟨x,hx,he⟩ := hτ.restricted (odd := false) hN hn hm
  obtain ⟨θ,hθ,hθ'⟩ := M.coordinates.neighbor hA hconn (restrict_anti hn hm.1) hδ hx he
  apply lowest_and_negative_neighbor ha X δ hlow H hpos
  refine ⟨θ,hθ',J v,?_,hv₀⟩
  refine (hb τ (hτ.admissible hm)).maps J _ (fun σ hσ ↦ ?_) v hv
  rw [inCoordinates_isotypic]
  exact M.isotypic_le L hN hn hm hbal (M.support_of_evaluation L heval) hτ hσ hθ

end ClassicalFPP.SectionNine
