import AlgebraicFPP.Symplectic.FibreRestriction
import Mathlib.LinearAlgebra.Basis.Basic

/-! The two maps between Cartans for a family of matrix factors. -/

noncomputable section
open Matrix LieAlgebra Module
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}


section Lifting
variable {H K V : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing K] [LieAlgebra ℂ K]
  [LieRing V] [LieAlgebra ℂ V] (p : H →ₗ⁅ℂ⁆ V) (hp : Function.Injective p)
  (f : K →ₗ⁅ℂ⁆ V) (b : Basis J ℂ K) (v : J → H) (hv : ∀ j, p (v j) = f (b j))

include hv in
private theorem lift_axis (x : K) : p (b.constr ℂ v x) = f x := by
  have he : p.toLinearMap.comp (b.constr ℂ v) = f.toLinearMap := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,Basis.constr_basis]
    exact hv j
  exact DFunLike.congr_fun he x

private def axisHom (hp : Function.Injective p) (hv : ∀ j, p (v j) = f (b j)) :
    K →ₗ⁅ℂ⁆ H where
  toLinearMap := b.constr ℂ v
  map_lie' := by
    intro x y
    apply hp
    change p (b.constr ℂ v ⁅x,y⁆) = p ⁅b.constr ℂ v x,b.constr ℂ v y⁆
    rw [lift_axis p f b v hv,p.map_lie,lift_axis p f b v hv,
      lift_axis p f b v hv,f.map_lie]

include hp hv in
private theorem axisHom_eq : p.comp (axisHom p f b v hp hv) = f :=
  LieHom.ext (lift_axis p f b v hv)

end Lifting

namespace Selection
variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [Fintype I] [Fintype J] (a : Selection w u) (D : Realization L w) (E : Realization M u)
variable [DecidableEq I] [DecidableEq J]
    {H K : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing K] [LieAlgebra ℂ K]
    (p : H →ₗ⁅ℂ⁆ L) (q : K →ₗ⁅ℂ⁆ M) (hp : Function.Injective p) (hq : Function.Injective q)
    (b : Basis I ℂ H) (c : Basis J ℂ K)
    (hb : ∀ i, D.matrix (p (b i)) = single i i 1)
    (hc : ∀ j, E.matrix (q (c j)) = single j j 1)

local notation "s" => (a.product D E).toLieHom.comp (LieHom.inl ℂ M (a.project D E).ker)
local notation "t" => (LieHom.fst ℂ M (a.project D E).ker).comp (a.product D E).symm.toLieHom

include hb hc in
theorem extends_axis (j : J) : p (b (a.axis j)) = (s) (q (c j)) := by
  apply D.inj
  change D.matrix (p (b (a.axis j))) = D.matrix (a.product D E (q (c j),0))
  rw [hb,a.product_matrix D E,hc,extend_single,a.equiv_val]

def restrictAxis (i : I) : K :=
  if hi : a.indicator i = 1 then c (a.equiv.symm ⟨i,hi⟩) else 0

include hb hc in
theorem projects_axis (i : I) : q (a.restrictAxis c i) = (t) (p (b i)) := by
  apply E.inj
  change E.matrix (q (a.restrictAxis c i)) = E.matrix (((a.product D E).symm (p (b i))).1)
  rw [a.product_first D E,hb]
  unfold restrictAxis
  split
  next hi =>
    rw [hc]
    have he := restrict_extend a.equiv
      (single (a.equiv.symm ⟨i,hi⟩) (a.equiv.symm ⟨i,hi⟩) 1)
    rw [extend_single,a.equiv.apply_symm_apply] at he
    exact he.symm
  next hi =>
    have hne (j : J) : i ≠ (a.equiv j).val := fun hj ↦ hi (hj.symm ▸ (a.equiv j).property)
    rw [map_zero,map_zero]
    ext j k
    have hne' (j : J) : (a.equiv j).val ≠ i := (hne j).symm
    simp [restrict,single_apply,hne,hne']

include hp hb hc in
theorem cartan_inclusion :
    ∃ l : K →ₗ⁅ℂ⁆ H, p.comp l = (s).comp q ∧ ∀ j, l (c j) = b (a.axis j) := by
  have hm : ∀ j, p (b (a.axis j)) = ((s).comp q) (c j) := a.extends_axis D E p q b c hb hc
  refine ⟨axisHom p ((s).comp q) c (b ∘ a.axis) hp hm,
    axisHom_eq p hp ((s).comp q) c (b ∘ a.axis) hm,fun j ↦ ?_⟩
  change c.constr ℂ (b ∘ a.axis) (c j) = _
  simp only [Basis.constr_basis,Function.comp_apply]

include hq hb hc in
theorem cartan_projection : ∃ l : H →ₗ⁅ℂ⁆ K, q.comp l = (t).comp p := by
  have hm : ∀ i, q (a.restrictAxis c i) = ((t).comp p) (b i) := a.projects_axis D E p q b c hb hc
  exact ⟨_,axisHom_eq q hq ((t).comp p) b (a.restrictAxis c) hm⟩

end Selection
end ClassicalFPP.PolarRestriction.Fibre
