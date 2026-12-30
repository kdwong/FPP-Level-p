import SharedGK.Modules.Basic
import AlgebraicFPP.InvariantDifferentialTranslation
import AlgebraicFPP.InvariantDifferentialPullback
import ClassicalFPP.RationalPointHomBialgebra

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A}
  {a x : A} {b y : B}

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hb : AlgebraicPointsSeparate B) (hc : ∀ e : B, e*e = e → e = 0 ∨ e = 1)

variable (r : A →ₐ[ℂ] B)
  (h₁ : ∀ a, Coalgebra.counit (R := ℂ) (r a) = Coalgebra.counit a)
  (hd : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) a, D.val (r a) = r ((j D).val a))

include hb hc h₁ hd in
theorem pullback_multiplication (p q : Points B) :
    toConv ((p*q).ofConv.comp r) =
      toConv (p.ofConv.comp r) * toConv (q.ofConv.comp r) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  change (p*q).ofConv (r x) =
    (toConv (p.ofConv.comp r) * toConv (q.ofConv.comp r)).ofConv x
  rw [← leftTranslate_eval,← leftTranslate_eval,translate_pullback hb hc r h₁ hd]
  rfl

include hb hc in
/-- The homomorphism of algebras determined by invariant derivatives
commutes with the coproduct. Its differential is the prescribed map. -/
theorem bialgebra_map (h : ∀ a : A, ∃ b, Matches j a b) :
    ∃ s : A →ₐc[ℂ] B, ∀ D, coordinateTangentMap s D = j D := by
  obtain ⟨f,hf,he⟩ := algebra_map hb hc h
  let ρ : Points B →* Points A :=
    { toFun := fun p ↦ toConv (p.ofConv.comp f)
      map_one' := WithConv.ext (AlgHom.ext hf)
      map_mul' := pullback_multiplication hb hc f hf he }
  let s := bialgHomOfPointHom hb f ρ (fun _ ↦ rfl)
  refine ⟨s,fun D ↦ ?_⟩
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro a
  rw [coordinateTangentMap_functional]
  change Coalgebra.counit (R := ℂ) (D.val (f a)) =
    Coalgebra.counit (R := ℂ) ((j D).val a)
  rw [he,hf]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
