import AlgebraicFPP.AngularRealization
import ClassicalFPP.SectionNineTwoSummands
import ClassicalFPP.SectionNineInduced

/-! The restriction to the prescribed summand for even special linear groups. -/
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


/-- Both signs are detected on a single summand. The positive vector
comes from the lowest orthogonal type. The plane weights exclude the
opposite orientation on this type as well as on its relevant neighbors. -/
theorem induced_indefinite
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (realization : Angular.Realized W ha X F) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter)
    (hN : N = (m+1)+(m+1)) (hn : m+1 ≤ N)
    (M : TypeBD.Matrices W (m+1) false) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hm : Admissible N μ) (hbal : evenCount μ = oddCount μ)
    (δ : CompactType A₀) (hδ : W.IsHighestWeight δ (weight M.q (row (restrictRow hn μ))))
    (hlow : W.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj) δ)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn (P := P) (E) X H)
    (π : (Fin N → ℕ) → CompactType A) (parity : κ → Bool)
    (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (G : (inCoordinates R Z).InvariantHermitianForm γ)
    (ι₀ : (E).K →* R.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp ι₀) X.obj.compactAction)
    (r : R.K)
    (he : Function.Bijective fun v ↦ (J v,J (Z.obj.compactAction r v)))
    (hg : ∀ v w, G.toForm v w = H (J v) (J w) +
      H (J (Z.obj.compactAction r v)) (J (Z.obj.compactAction r w)))
    (K : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K.complexPoints k) = K.complexPoints k)
    (hμ : (π μ).Occurs (inCoordinates R Z).coaction)
    (transfer : ∀ B : (inCoordinates R Z).InvariantHermitianForm γ, B.toForm.Nondegenerate →
      (∃ u ∈ (π μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm u u).re) →
      ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
        IndexComparison R Z B (π τ) (D.factor k))
    (hb : ∀ τ, Admissible N τ → Branches (E) ι₀ (R.action (π τ).action)
      (M.Constituent (restrictRow hn τ)))
    (heval : ∀ η : CompactType A₀, η.Occurs (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj) →
      M.PlaneEvaluation L (restrictRow hn μ) η) :
    IndefiniteOn H (ABPTV.firstLevel (E) W X) := by
  obtain ⟨hs,hc⟩ := realization.stages hX ξ hχ
  obtain ⟨G',H',hnd,hsg,hsum,hu,u,hu',hpos⟩ := normalize_induced R K hreal (π μ) hμ
    J.toLinearMap r he H hH.2.2 G hg
  have hp : J u ∈ δ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj) := by
    refine (hb μ hm).maps J _ (fun η hη ↦ ?_) u hu'
    rw [inCoordinates_isotypic]
    by_cases ho : η.Occurs (Representations.coaction (P := P.pairCoordinates) (R := (E)) X.obj)
    · exact SectionSeven.same_highest_isotypic L
        (M.positive_of_occurs L (M.support_of_evaluation L heval) η ho (fun _ ↦ rfl) hη)
        hδ _
    rw [η.isotypic_eq_bot_of_absent _ ho]
    exact bot_le
  apply indefinite_of_normalized hsg
  exact real_induced L R ha X F hX hi hs hno ξ hout hc hN hn M hA hconn hm hbal δ hδ
    hlow H' ⟨J u,hp,hpos⟩ π parity orders G' (transfer G' hnd hu) ι₀ J hsum hb heval

end ClassicalFPP.SectionNine
