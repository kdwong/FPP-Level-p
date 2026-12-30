import AlgebraicFPP.Symplectic.CommonPoint
import AlgebraicFPP.Symplectic.Dominance
import AlgebraicFPP.Symplectic.Arc
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Common regular values of polynomial parametrizations of a vector space. -/

noncomputable section
open MvPolynomial Module
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.CommonPoint

variable {k I J V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- Each linear function on the target pulls back to a polynomial. -/
def RegularMap (F : (I → k) → V) : Prop :=
  ∀ L : Dual k V, ∃ p : MvPolynomial I k, ∀ b, eval b p = L (F b)

/-- Every vector is the derivative of a polynomial curve in the image through
the given base point. -/
def AllTangents (F : (I → k) → V) (v : V) : Prop :=
  ∀ a, ∃ c : k → I → k, Arc (fun t ↦ F (c t)) v a

variable [FiniteDimensional k V] [Infinite k]

omit [FiniteDimensional k V] in
theorem coordinates {ι : Type} (e : V ≃ₗ[k] (ι → k))
    {F : (I → k) → V} {v : V} (hF : RegularMap F) (hv : AllTangents F v) :
    ∃ f : MvPolynomial ι k →ₐ[k] MvPolynomial I k,
      Function.Injective f ∧ ∀ b i, eval b (f (X i)) = e (F b) i := by
  let L : ι → Dual k V := fun i ↦ (LinearMap.proj i).comp e.toLinearMap
  choose p hp using fun i ↦ hF (L i)
  refine ⟨aeval p, injective_of_tangents p (e v) ?_, ?_⟩
  · intro y
    obtain ⟨c,hc⟩ := hv (e.symm y)
    choose u hu hu0 hu1 using fun i ↦ hc.polynomial (L i)
    refine ⟨u,hu0,fun i ↦ ?_,fun t ↦ ⟨c t,fun i ↦ (hp i _).trans (hu i t).symm⟩⟩
    exact (hu1 i).trans (congrFun (e.apply_symm_apply y) i)
  · intro b i
    rw [aeval_X]
    exact hp i b

/-- Two parametrizations admitting all tangent directions meet even after
one removes the zero set of a nonzero polynomial from each parameter space. -/
theorem meet [IsAlgClosed k] [Finite I] [Finite J]
    {F : (I → k) → V} {G : (J → k) → V} {v w : V}
    (hF : RegularMap F) (hv : AllTangents F v)
    (hG : RegularMap G) (hw : AllTangents G w)
    {a : MvPolynomial I k} {b : MvPolynomial J k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y, eval x a ≠ 0 ∧ eval y b ≠ 0 ∧ F x = G y := by
  classical
  let e := (Module.finBasis k V).equivFun
  obtain ⟨f,hf,hf'⟩ := coordinates e hF hv
  obtain ⟨g,hg,hg'⟩ := coordinates e hG hw
  obtain ⟨x,y,hx,hy,h⟩ := common_away f g hf hg ha hb
  have ex (p : MvPolynomial I k) : eval (x ∘ X) p = x p :=
    DFunLike.congr_fun (aeval_unique x).symm p
  have ey (p : MvPolynomial J k) : eval (y ∘ X) p = y p :=
    DFunLike.congr_fun (aeval_unique y).symm p
  refine ⟨x ∘ X, y ∘ X, by rwa [ex], by rwa [ey], e.injective ?_⟩
  ext i
  rw [← hf', ← hg', ex, ey, h]

end ClassicalFPP.CommonPoint
