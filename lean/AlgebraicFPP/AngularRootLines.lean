import AlgebraicFPP.AngularNilradical
import AlgebraicFPP.AngularRootStep
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Root vectors adapted to an involution acting by minus one on the Cartan. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

def coroot (i : Pos C) : C.h := IsKilling.coroot i.val.val

theorem root_coroot (i : Pos C) : root C i (coroot C i) = 2 :=
  IsKilling.root_apply_coroot (C.h.isNonZero_coe_root i.val)

theorem space_bracket {a : Dual ℂ C.h} {x : g} (hx : x ∈ space C a) (T : C.h) :
    ⁅T.val,x⁆ = a T • x :=
  IsKilling.lie_eq_smul_of_mem_rootSpace
    (show x ∈ rootSpace C.h (a : C.h → ℂ) from hx) T

theorem mem_space {a : Dual ℂ C.h} {x : g} (h : ∀ T : C.h, ⁅T.val,x⁆ = a T • x) :
    x ∈ space C a := by
  apply LieModule.weightSpace_le_genWeightSpace
  exact (LieModule.mem_weightSpace _ _).mpr h

theorem space_span {a : Dual ℂ C.h} (hd : finrank ℂ (space C a) = 1)
    {x : g} (hx : x ∈ space C a) (hn : x ≠ 0) :
    space C a = Submodule.span ℂ {x} := by
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  intro y hy
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd (x := ⟨x,hx⟩)
    (fun h ↦ hn (congrArg Subtype.val h)) ⟨y,hy⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

theorem pos_dim (i : Pos C) : finrank ℂ (space C (root C i)) = 1 :=
  IsKilling.finrank_rootSpace_eq_one i.val.val (C.h.isNonZero_coe_root i.val)

theorem neg_dim (i : Pos C) : finrank ℂ (space C (-root C i)) = 1 :=
  IsKilling.finrank_rootSpace_eq_one (-i.val.val) (by simpa using C.h.isNonZero_coe_root i.val)

theorem reverse_space (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ T : C.h, θ T.val = -T.val)
    {a : Dual ℂ C.h} {x : g} (hx : x ∈ space C a) : θ x ∈ space C (-a) := by
  apply mem_space
  intro T
  have he := congrArg θ (space_bracket C hx T)
  rw [LieEquiv.map_lie, hθ, neg_lie, map_smul] at he
  rw [LinearMap.neg_apply, neg_smul]
  exact neg_eq_iff_eq_neg.mp he

/-- Normalization of the root vectors with θ E = -F. -/
structure RootPair (i : Pos C) (θ : g ≃ₗ⁅ℂ⁆ g) where
  E : g
  F : g
  positive : E ∈ space C (root C i)
  negative : F ∈ space C (-root C i)
  triple : IsSl2Triple (coroot C i).val E F
  reversed : θ E = -F

theorem root_pair_exists (i : Pos C) (θ : g ≃ₗ⁅ℂ⁆ g)
    (hθ : ∀ T : C.h, θ T.val = -T.val) : Nonempty (RootPair C i θ) := by
  have hi := C.h.isNonZero_coe_root i.val
  obtain ⟨h,x,y,ht,hx,hy⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
  have hh : h = (coroot C i).val := ht.h_eq_coroot hi hx hy
  subst h
  have hp : x ∈ space C (root C i) := hx
  have hm : -(θ x) ∈ space C (-root C i) :=
    Submodule.neg_mem _ (reverse_space C θ hθ hp)
  have hn : -(θ x) ≠ 0 := neg_ne_zero.mpr ((map_ne_zero_iff θ θ.injective).mpr ht.e_ne_zero)
  have hmy : y ∈ space C (-root C i) := hy
  rw [space_span C (neg_dim C i) hm hn] at hmy
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmy
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  let E := b • x
  let F := b • -(θ x)
  have he : E ∈ space C (root C i) := Submodule.smul_mem _ b hp
  have hf : F ∈ space C (-root C i) := Submodule.smul_mem _ b hm
  refine ⟨⟨E,F,he,hf,⟨ht.h_ne_zero,?_,?_,?_⟩,?_⟩⟩
  · change ⁅b • x,b • -(θ x)⁆ = _
    rw [smul_lie, lie_smul, smul_smul, ← pow_two, hb, ← lie_smul, ha, ht.lie_e_f]
  · rw [space_bracket C he, root_coroot]
    simp [two_smul]
  · rw [space_bracket C hf, LinearMap.neg_apply, root_coroot]
    simp [two_smul, neg_smul]
  · change θ (b • x) = -(b • -(θ x))
    rw [map_smul, smul_neg, neg_neg]

end ClassicalFPP.OrdinaryInduction.Angular
