import ClassicalFPP.SectionEightOppositePairing
import AlgebraicFPP.NormalizedHermitianPart

/-! A normalized invariant form from the pairing at opposite exponents. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight
open ABPTV RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation}
  {M N J : HC.{0} R.pair} {n : ℕ}
namespace OppositePairing
variable {γ : PairConjugation P} (B : OppositePairing R γ N M)

/-- An ordinary long intertwiner normalized at a character vector
gives a normalized Hermitian form on the source. -/
theorem normalized_form (p : M ⟶ N) (u : M.obj.V)
    (hu : B.form (GK.linear p.hom u) u = 1) :
    ∃ H : (inCoordinates R M).InvariantHermitianForm γ, H.toForm u u = 1 := by
  refine hermitian_of_pairing γ (inCoordinates R M) (B.form.comp (GK.linear p.hom)) ?_ ?_ u hu
  · intro d x y
    change B.form (GK.linear p.hom (M.obj.lieAction d x)) y = _
    rw [GK.lie]
    exact B.lie d _ _
  intro k x y
  let f : inCoordinates R M ⟶ inCoordinates R N := p.hom
  change B.form (Representations.linearMap f
    (atPoint (γ.coordinate.point k).ofConv (inCoordinates R M).coaction x))
    (atPoint k.ofConv (inCoordinates R M).coaction y) = _
  rw [← atPoint_natural (γ.coordinate.point k).ofConv (Representations.linearMap f)
    (Representations.morphism_intertwines f).2.symm x]
  exact B.compact k _ _

end OppositePairing

end ClassicalFPP.SectionEight
