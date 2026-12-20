import ClassicalFPP.PairFiniteDual

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g} (hA : AlgebraicPointsSeparate A)
  (T : PairModule.{u} P) [FiniteDimensional ℂ T.V]

/-- Evaluation identifies a finite-dimensional pair module with its double contragredient. -/
def finiteDualModuleBidualIso :
    T ≅ finiteDualModule hA (finiteDualModule hA T) := by
  let U := finiteDualModule hA T
  let V := finiteDualModule hA U
  let e : T.V ≃ₗ[ℂ] V.V := Module.evalEquiv ℂ T.V
  refine isoOfLinearEquiv e ⟨?_, ?_⟩
  · intro x v
    apply LinearMap.ext
    intro f
    change f (T.action x v) = V.action x (e v) f
    rw [finiteDualModule_action_apply hA U]
    change f (T.action x v) = -U.action x f v
    rw [finiteDualModule_action_apply hA T, neg_neg]
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    let r : WithConv (A →ₐ[ℂ] ℂ) := toConv p
    apply LinearMap.ext
    intro f
    change f (atPoint r.ofConv T.coaction v) = atPoint r.ofConv V.coaction (e v) f
    rw [finiteDualModule_atPoint hA U]
    change f (atPoint r.ofConv T.coaction v) = atPoint (r⁻¹).ofConv U.coaction f v
    rw [finiteDualModule_atPoint hA T, inv_inv]

end ClassicalFPP.PairModule

