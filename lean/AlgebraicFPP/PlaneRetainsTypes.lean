import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSeparation

/-! Multiplicity one and occurrence in a quotient exclude vanishing of an entire type. -/
noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 525000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule
namespace PlaneProjection
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{0} B)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [c : TauCeti.Comodule ℂ B V] [d : TauCeti.Comodule ℂ B W]

    {U : Type} [AddCommGroup U] [Module ℂ U] [a : TauCeti.Comodule ℂ B U]

include hB hr in
theorem vanish (f : Hom ℂ B V W) (hf : Function.Surjective f)
    (hm : finrank ℂ (Hom ℂ B U V) = 1)
    (i : Hom ℂ B U W) (hi : i ≠ 0) (q : Hom ℂ B V U)
    (v : V) (hv : f v = 0) : q v = 0 := by
  obtain ⟨g,h⟩ := exists_inner_inverse hB hr f
  have hg (w : W) : f (g w) = w := by
    obtain ⟨v,rfl⟩ := hf w
    exact h v
  let j := g.comp i
  have hj (u : U) : f (j u) = i u := hg _
  have hne : j ≠ 0 := by
    intro h
    apply hi
    refine Hom.ext fun u ↦ ?_
    exact (hj u).symm.trans ((congrArg f (DFunLike.congr_fun h u)).trans (map_zero f.toLinearMap))
  have he := hom_ext_of_multiplicity_one hB hr j hne hm q ((q.comp g).comp f)
    (fun u ↦ congrArg (fun w ↦ q (g w)) (hj u).symm)
  have hh : q v = q (g (f v)) := DFunLike.congr_fun he v
  exact hh.trans ((congrArg (q.comp g) hv).trans (map_zero (q.comp g).toLinearMap))

/-- The multiplicity and occurrence conditions for all compact types
containing a nonzero vector with the prescribed compact weights. -/
def Retains (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W) (S : V → Prop) : Prop :=
  letI := c
  letI := d
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    [_a : TauCeti.Comodule ℂ B U],
    (∀ L : TauCeti.Subcomodule ℂ B U, L = ⊥ ∨ L = ⊤) →
    (∃ (k : Hom ℂ B U V) (u : U), k u ≠ 0 ∧ S (k u)) →
    finrank ℂ (Hom ℂ B U V) = 1 ∧ ∃ i : Hom ℂ B U W, i ≠ 0

include hB hr in
theorem Retains.injective {S : V → Prop} (h : Retains V W c d S)
    (f : Hom ℂ B V W) (hf : Function.Surjective f)
    (v : V) (hv : f v = 0) (hs : ∀ e : Hom ℂ B V V, S (e v)) : v = 0 := by
  by_contra hn
  obtain ⟨U,_,_,_,_,a,ha,q,hq⟩ := separates hB hr v hn
  let := a
  obtain ⟨k,hk⟩ := exists_inner_inverse hB hr q
  have hne : k (q v) ≠ 0 := by
    intro h₀
    exact hq ((hk v).symm.trans ((congrArg q h₀).trans (map_zero q.toLinearMap)))
  obtain ⟨hm,i,hi⟩ := h U ha ⟨k,q v,hne,hs (k.comp q)⟩
  exact hq (vanish hB hr f hf hm i hi q v hv)

#print axioms Retains.injective
end PlaneProjection
end ClassicalFPP.RationalComodule
