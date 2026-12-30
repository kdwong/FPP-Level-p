import SharedGK.Modules.Basic
import ClassicalFPP.LanglandsIntertwinerForms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleMultiplicity

/-! Irreducible quotients selected by a compact type of multiplicity one. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra ComplexConjugate TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionThree

/-- Normalization by a nonzero diagonal value removes a scalar in the
adjoint relation for the form of an intertwiner. -/
theorem isSymm_normalized_of_adjoint_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u : V) (hu : B u u ≠ 0)
    (c : ℂ) (h : ∀ x y, conj (B x y) = c * B y x) :
    (((B u u)⁻¹ : ℂ) • B).IsSymm := by
  constructor
  intro x y
  change conj ((B u u)⁻¹ * B x y) = (B u u)⁻¹ * B y x
  have hconj : conj (B u u) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu
  rw [map_mul, map_inv₀]
  apply mul_left_cancel₀ hconj
  calc
    _ = conj (B x y) := by rw [← mul_assoc, mul_inv_cancel₀ hconj, one_mul]
    _ = c * B y x := h x y
    _ = _ := by rw [h u u, ← mul_assoc, mul_assoc c, mul_inv_cancel₀ hu, mul_one]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The image of the first kernel in the second simple quotient is zero.
Otherwise the distinguished compact type lifts into the first kernel. -/
private theorem simpleQuotient_ker_le
    {K g F V S T : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    {ρ : Representation ℂ K V} (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    [IsSemisimpleRepresentation ρ] {μ : Representation ℂ K F}
    (i : μ.IntertwiningMap ρ) (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    {π : Representation ℂ K S} (l : g →ₗ⁅ℂ⁆ Module.End ℂ S)
    {τ : Representation ℂ K T} (r : g →ₗ⁅ℂ⁆ Module.End ℂ T)
    [IsSimpleModule (jointActionAlgebra τ r) T]
    (p : ρ.IntertwiningMap π) (q : ρ.IntertwiningMap τ)
    (hpL : ∀ X v, p (d X v) = l X (p v))
    (hqL : ∀ X v, q (d X v) = r X (q v))
    (hpμ : ∃ u, p (i u) ≠ 0) (hqμ : ∃ u, q (i u) ≠ 0) :
    p.toLinearMap.ker ≤ q.toLinearMap.ker := by
  let N : Subrepresentation ρ := p.ker ρ π
  let j : N.toRepresentation.IntertwiningMap ρ :=
    ⟨N.toSubmodule.subtype, fun _ ↦ rfl⟩
  let f := q.comp j
  have hs := semisimpleCompactAction_of_injective (inferInstance : IsSemisimpleRepresentation ρ)
    j N.toSubmodule.subtype_injective
  let _ := IsSimpleModule.nontrivial (jointActionAlgebra τ r) T
  rcases (isSimpleModule_jointActionModule_iff τ r).mp inferInstance
      (LinearMap.range f.toLinearMap) (by
        rintro k _ ⟨x, rfl⟩
        exact ⟨N.toRepresentation k x, f.isIntertwining _ _ k x⟩) (by
        rintro X _ ⟨x, rfl⟩
        have hz : p x.val = 0 := x.property
        exact ⟨⟨d X x.val, show p (d X x.val) = 0 by rw [hpL, hz, map_zero]⟩, hqL X x.val⟩)
    with hb | ht
  · exact fun v hv ↦ LinearMap.congr_fun (LinearMap.range_eq_bot.mp hb) (⟨v, hv⟩ : N.toSubmodule)
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_semisimple hs f
    (LinearMap.range_eq_top.mp ht) (q.comp i)
  obtain ⟨v, hv⟩ := hqμ
  have hn : j.comp a ≠ 0 := by
    intro he
    have h0 : j (a v) = 0 := DFunLike.congr_fun he v
    exact hv ((ha v).symm.trans ((congrArg q h0).trans (map_zero q)))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (j.comp a) hn).mp hm i
  obtain ⟨u, hu⟩ := hpμ
  have he : c • (a u).val = i u := DFunLike.congr_fun hc u
  exact (hu (by rw [← he, map_smul, show p (a u).val = 0 from (a u).property, smul_zero])).elim

/-- Two irreducible quotients of a common Harish–Chandra module have the
same kernel if both retain a compact type of multiplicity one. -/
theorem jointQuotient_ker_eq_of_multiplicity_one
    {K g F V S T : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    [IsSemisimpleRepresentation ρ] (μ : Representation ℂ K F)
    (i : μ.IntertwiningMap ρ)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (π : Representation ℂ K S) (l : g →ₗ⁅ℂ⁆ Module.End ℂ S)
    (τ : Representation ℂ K T) (r : g →ₗ⁅ℂ⁆ Module.End ℂ T)
    [IsSimpleModule (jointActionAlgebra π l) S] [IsSimpleModule (jointActionAlgebra τ r) T]
    (p : ρ.IntertwiningMap π) (q : ρ.IntertwiningMap τ)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hpL : ∀ X v, p (d X v) = l X (p v))
    (hqL : ∀ X v, q (d X v) = r X (q v))
    (hpμ : ∃ u, p (i u) ≠ 0) (hqμ : ∃ u, q (i u) ≠ 0) :
    p.toLinearMap.ker = q.toLinearMap.ker := by
  exact le_antisymm (simpleQuotient_ker_le d i hm l r p q hpL hqL hpμ hqμ)
    (simpleQuotient_ker_le d i hm r l q p hqL hpL hqμ hpμ)

/-- An intertwiner with an invariant mixed pairing and an adjoint
identity up to scalar defines an invariant Hermitian form after
normalization on a nonzero diagonal entry. -/
theorem normalizedIntertwiningForm_invariant
    {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (dV : L →ₗ⁅ℝ⁆ Module.End ℂ V) (dW : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (A : ρ.IntertwiningMap σ) (hA : ∀ x v, A (dV x v) = dW x (A v))
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hBK : ∀ k w v, B (σ k w) (ρ k v) = B w v)
    (hBL : ∀ x w v, B (dW x w) v + B w (dV x v) = 0)
    (u : V) (hu : B (A u) u ≠ 0)
    (c : ℂ) (hAdj : ∀ v w, conj (B (A v) w) = c * B (A w) v) :
    let D := (conj (B (A u) u))⁻¹ • A
    IsInvariantHermitianForm ρ dV (intertwiningForm B D.toLinearMap) ∧ B (D u) u = 1 := by
  let normalization := B (A u) u
  let D := (conj normalization)⁻¹ • A
  have hD : ∀ x v, D (dV x v) = dW x (D v) := by
    intro x v
    change (conj normalization)⁻¹ • A (dV x v) = dW x ((conj normalization)⁻¹ • A v)
    rw [hA, map_smul]
  have he : intertwiningForm B D.toLinearMap = normalization⁻¹ • intertwiningForm B A.toLinearMap := by
    ext v w
    change B ((conj normalization)⁻¹ • A v) w = normalization⁻¹ * B (A v) w
    rw [map_smulₛₗ, map_inv₀, starRingEnd_self_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨⟨?_, intertwiningForm_group_invariant B D hBK,
    intertwiningForm_lie_invariant B D.toLinearMap dV dW hD hBL⟩, ?_⟩
  · rw [he]
    exact isSymm_normalized_of_adjoint_scalar (intertwiningForm B A.toLinearMap) u hu c hAdj
  · have hval := congrArg (fun H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ ↦ H u u) he
    change B (D u) u = normalization⁻¹ * normalization at hval
    exact hval.trans (inv_mul_cancel₀ hu)


/-- The form of a long intertwiner descends to a prescribed irreducible
quotient when the irreducible image and that quotient retain the same
multiplicity-one compact type. -/
theorem prescribedQuotientForm_of_multiplicity_one
    {K g₀ F V W J : Type*} [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [AddCommGroup J] [Module ℂ J] [Module ℝ J] [IsScalarTower ℝ ℂ J]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W) (η : Representation ℂ K J)
    [IsSemisimpleRepresentation ρ] (μ : Representation ℂ K F)
    (i : μ.IntertwiningMap ρ) (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (A : ρ.IntertwiningMap σ) (q : ρ.IntertwiningMap η) (hq : Function.Surjective q)
    (dV : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dI : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ A.range.toSubmodule)
    (dJ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ J)
    [IsSimpleModule (jointActionAlgebra A.range.toRepresentation dI) A.range.toSubmodule]
    [IsSimpleModule (jointActionAlgebra η dJ) J]
    (hA : ∀ X v, A.toLinearMap.rangeRestrict (dV X v) = dI X (A.toLinearMap.rangeRestrict v))
    (hqLie : ∀ X v, q (dV X v) = dJ X (q v))
    (hAμ : ∃ u, A (i u) ≠ 0) (hqμ : ∃ u, q (i u) ≠ 0)
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (h : IsInvariantHermitianForm ρ (realLieAction dV) (intertwiningForm B A.toLinearMap)) :
    ∃ H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ,
      IsInvariantHermitianForm η (realLieAction dJ) H ∧ H.Nondegenerate ∧
        ∀ v w, H (q v) (q w) = B (A v) w := by
  let a : ρ.IntertwiningMap A.range.toRepresentation :=
    ⟨A.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (A.isIntertwining ρ σ k v)⟩
  have haμ : ∃ u, a (i u) ≠ 0 := by
    obtain ⟨u, hu⟩ := hAμ
    exact ⟨u, fun hzero ↦ hu (congrArg Subtype.val hzero)⟩
  have hk := jointQuotient_ker_eq_of_multiplicity_one ρ dV μ i hm
    A.range.toRepresentation dI η dJ a q A.toLinearMap.surjective_rangeRestrict hq
    hA hqLie haμ hqμ
  have hk' : A.toLinearMap.ker = a.toLinearMap.ker := by
    ext v
    exact ⟨fun hv ↦ Subtype.ext hv, fun hv ↦ congrArg Subtype.val hv⟩
  exact prescribedQuotientForm_of_intertwiner A q hq (hk'.trans hk)
    (realLieAction dV) (realLieAction dJ) (fun X v ↦ hqLie (1 ⊗ₜ[ℝ] X) v) B hB h

end ClassicalFPP.SectionThree
