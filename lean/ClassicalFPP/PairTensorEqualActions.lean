import SharedGK.Modules.Basic
import ClassicalFPP.PairTensorNonemptyCoordinates

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

open Representations

private theorem fold_action_eq (x y : g) (W : Representations.{0} P)
    (hW : W.action x = W.action y) (l : List (Representations.{0} P))
    (h : ∀ T ∈ l, T.action x = T.action y) :
    (l.foldr rationalTensorProduct W).action x = (l.foldr rationalTensorProduct W).action y := by
  induction l with
  | nil => exact hW
  | cons T l ih =>
    let U := l.foldr rationalTensorProduct W
    have hT := h T List.mem_cons_self
    have hU : U.action x = U.action y := ih fun V hv ↦ h V (List.mem_cons_of_mem _ hv)
    change (rationalTensorProduct T U).action x = (rationalTensorProduct T U).action y
    apply TensorProduct.ext'
    intro v w
    refine (rationalTensorProduct_action_tmul T U x v w).trans ?_
    refine Eq.trans ?_ (rationalTensorProduct_action_tmul T U y v w).symm
    rw [hT, hU]

/-- Two Lie algebra elements inducing the same endomorphism on each
factor induce the same endomorphism on their tensor product. -/
theorem nonemptyPairTensor_action_eq {r : ℕ}
    (T : Fin (r + 1) → Representations.{0} P) (Z : Representations.{0} P)
    (hZ : Z = nonemptyPairTensor T) (x y : g)
    (h : ∀ i, (T i).action x = (T i).action y) : Z.action x = Z.action y := by
  subst Z
  refine fold_action_eq x y _ (h (Fin.last r))
    (List.ofFn (fun i : Fin r ↦ T i.castSucc)) ?_
  intro U hU
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
  exact h i.castSucc

end ClassicalFPP
