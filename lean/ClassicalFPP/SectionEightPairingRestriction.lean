import ClassicalFPP.SectionEightOppositePairing

/-! Restriction of the opposite pairing along a morphism in the second variable. -/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight.OppositePairing
open ABPTV RationalComodule Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation}
  {M N J : HC.{0} R.pair} {γ : PairConjugation P}
  (B : OppositePairing R γ N M)
  {U : HC.{0} R.pair} (i : U ⟶ M)

def restrictRight : OppositePairing R γ N U where
  form := B.form.compl₂ (GK.linear i.hom)
  lie X v w := by
    change B.form (N.obj.lieAction X v) (GK.linear i.hom w) =
      B.form v (GK.linear i.hom (-U.obj.lieAction (γ.lie X) w))
    rw [B.lie,map_neg (GK.linear i.hom),GK.lie]
  compact k v w := by
    let f : inCoordinates R U ⟶ inCoordinates R M := i.hom
    change B.form _ (Representations.linearMap f
      (atPoint k.ofConv (inCoordinates R U).coaction w)) = _
    rw [← atPoint_natural k.ofConv (Representations.linearMap f)
      (Representations.morphism_intertwines f).2.symm w]
    exact B.compact k v _

theorem restrictRight_apply (v : N.obj.V) (w : U.obj.V) :
    (B.restrictRight i).form v w = B.form v (GK.linear i.hom w) := rfl

end ClassicalFPP.SectionEight.OppositePairing
