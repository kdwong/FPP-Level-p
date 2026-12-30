import AlgebraicFPP.CharacterCoefficient

/-! Normalization of a block intertwiner on the character line and
on the compact multiplicity spaces. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule

variable {Y : HC.{0} R.pair} (b : Module.Dual ℂ Y.obj.V)
  (hsep : ∀ x y, (∀ k, b (Y.obj.compactAction k x) = b (Y.obj.compactAction k y)) → x = y)
  (f : X ⟶ Y)

include hsep in
theorem transport_vector (y : Y.obj.V) (h : b (GK.linear f.hom F.vector) = 1)
    (hy : b y = 1) (he : ∀ k, Y.obj.compactAction k y = F.character k • y) :
    GK.linear f.hom F.vector = y := by
  apply hsep
  intro k
  rw [← GK.group,F.eigen,he,map_smul,map_smul,map_smul,h,hy]

variable {V I : Type} [AddCommGroup V] [Module ℂ V] (κ : I → R.K)
  (hf : ∀ x, (∀ i, F.value (X.obj.compactAction (κ i) x) = F.character (κ i) * F.value x) →
    b (GK.linear f.hom x) = F.value x)

include hsep hf in
/-- It suffices for an entire compact intertwiner to have the given
character on its scalar coefficient over the block. -/
theorem transport_compact {τ : Representation ℂ R.K V}
    (U : τ.IntertwiningMap X.obj.compactAction) (W : τ.IntertwiningMap Y.obj.compactAction)
    (h : ∀ v, F.value (U v) = b (W v))
    (hi : ∀ i v, F.value (U (τ (κ i) v)) = F.character (κ i) * F.value (U v))
    (v : V) : GK.linear f.hom (U v) = W v := by
  have he (w : V) : b (GK.linear f.hom (U w)) = b (W w) := by
    rw [← h]
    exact hf (U w) fun i ↦ by rw [← U.isIntertwining _ _,hi]
  apply hsep
  intro k
  rw [← GK.group,← U.isIntertwining _ _,← W.isIntertwining _ _,he]

end CharacterCoefficient
end ClassicalFPP.ABPTV
