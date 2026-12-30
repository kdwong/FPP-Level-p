import AlgebraicFPP.Symplectic.LieTensorProjection
import ClassicalFPP.RationalConnectedIntertwiners

/-! Passing a quotient of tensor products to an irreducible tensor factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B C D g h l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
  {R : GKCoordinates D l} [R.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ D)]
  (M Y : Representations.{0} R) (hp : AlgebraicPointsSeparate D)
  (hc : ∀ x : D, x * x = x → x = 0 ∨ x = 1) (hi : Y.IsIrreducible)

include hp hc hi in
theorem simple_quotient_of_lie_map (f : M.V →ₗ[ℂ] Y.V) (hn : f ≠ 0)
    (hf : ∀ x v, f (M.action x v) = Y.action x (f v)) :
    ∃ q : M ⟶ Y, Function.Surjective (linearMap q) := by
  letI := M.coaction
  letI := Y.coaction
  have hq : M.Intertwines Y f := by
    refine ⟨hf,Eq.symm (colinear_of_lieIntertwining_of_connected hp hc f ?_)⟩
    intro X v
    have he := hf (R.inclusion X) v
    rw [M.differential,Y.differential] at he
    exact he
  exact ⟨ofMap f hq,Y.lie_surjective_of_simple hp hc hi M.action f hn hf⟩

include hp hc hi in
/-- If a quotient intertwines the two restrictions to a common Lie
algebra and the target factor is irreducible, some coefficient in the
other tensor factor is a surjective morphism for the common pair. -/
theorem simple_quotient_of_tensor_factors
    (Z : Representations.{0} P) (J : Representations.{0} Q)
    (hn : Nontrivial J.V)
    (j : h → g) (u : l → g) (v : l → h) (he : ∀ x, j (v x) = u x)
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (T : M.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Surjective T)
    (ht : ∀ x m w, T (M.action x m ⊗ₜ[ℂ] w) = Z.action (u x) (T (m ⊗ₜ[ℂ] w)))
    (S : Y.V ⊗[ℂ] W' →ₗ[ℂ] J.V) (hS : Function.Bijective S)
    (hs : ∀ x y w, S (Y.action x y ⊗ₜ[ℂ] w) = J.action (v x) (S (y ⊗ₜ[ℂ] w)))
    (F : Z.V →ₗ[ℂ] J.V) (hF : Function.Surjective F)
    (hL : ∀ x z, F (Z.action (j x) z) = J.action x (F z)) :
    ∃ q : M ⟶ Y, Function.Surjective (linearMap q) := by
  obtain ⟨p,⟨z,hz⟩,h₁⟩ := J.tensor_first_map Y v S hS hs hn
  let f := p.comp (F.comp T)
  obtain ⟨m,w,hm⟩ : ∃ m w, f (m ⊗ₜ[ℂ] w) ≠ 0 := by
    by_contra! h
    obtain ⟨a,rfl⟩ := (hF.comp hT) z
    apply hz
    clear hz
    change f a = 0
    induction a using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add _ _ ha hb => rw [map_add,ha,hb,zero_add]
    | tmul x y => exact h x y
  let q := f.comp ((TensorProduct.mk ℂ M.V W).flip w)
  refine M.simple_quotient_of_lie_map Y hp hc hi q
    (fun e ↦ hm (LinearMap.congr_fun e m)) ?_
  intro x y
  change p (F (T (M.action x y ⊗ₜ[ℂ] w))) = Y.action x (p (F (T (y ⊗ₜ[ℂ] w))))
  rw [ht,← he,hL,h₁]

end ClassicalFPP.Representations
