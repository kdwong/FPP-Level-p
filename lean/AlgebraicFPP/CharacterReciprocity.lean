import AlgebraicFPP.CharacterBlockFunctional
import AlgebraicFPP.CharacterBlockTransport

/-! Normalized evaluation and Frobenius reciprocity for induction from a line. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X Y : HC.{0} R.pair}
namespace CharacterCoefficient

/-- Evaluation at the identity transforms under the compact Levi and
the parabolic Lie algebra. Compact translations separate vectors, and
every functional on the indicated source with this transformation law lifts. -/
structure InducingEvaluation (F : CharacterCoefficient R Y) (M : Subgroup R.K)
    (q : LieSubalgebra ℂ g) (α : q → ℂ) (U : HC.{0} R.pair) : Prop where
  compact : ∀ m ∈ M, ∀ v, F.value (Y.obj.compactAction m v) = F.character m * F.value v
  differential : ∀ Z : q, ∀ v, F.value (Y.obj.lieAction Z.val v) = α Z * F.value v
  separates : ∀ v w, (∀ k, F.value (Y.obj.compactAction k v) =
    F.value (Y.obj.compactAction k w)) → v = w
  lift : ∀ (φ : Module.Dual ℂ U.obj.V),
    (∀ m ∈ M, ∀ v, φ (U.obj.compactAction m v) = F.character m * φ v) →
    (∀ Z : q, ∀ v, φ (U.obj.lieAction Z.val v) = α Z * φ v) →
    ∃ f : U ⟶ Y, ∀ v, F.value (GK.linear f.hom v) = φ v

variable {F : CharacterCoefficient R X} {G : CharacterCoefficient R Y}
  {M : Subgroup R.K} {q : LieSubalgebra ℂ g} {α : q → ℂ}

theorem InducingEvaluation.intertwiner (H : G.InducingEvaluation M q α X)
    (hc : G.character = F.character)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B] {κ : (B →ₐ[ℂ] ℂ) → R.K}
    (h : F.HasBlockFunctional M q α κ) :
    ∃ f : X ⟶ Y, GK.linear f.hom F.vector = G.vector ∧
      ∀ v, (∀ a, F.value (X.obj.compactAction (κ a) v) = F.character (κ a) * F.value v) →
        G.value (GK.linear f.hom v) = F.value v := by
  obtain ⟨φ,h1,hk,ha,hv⟩ := h
  obtain ⟨f,hf⟩ := H.lift φ (by rw [hc]; exact hk) ha
  refine ⟨f,F.transport_vector G.value H.separates f G.vector ((hf _).trans h1)
    G.normalized (by rw [← hc]; exact G.eigen),fun v h ↦ (hf v).trans (hv v h)⟩

end CharacterCoefficient

end ClassicalFPP.ABPTV
