import ClassicalFPP.SectionThreeDeformation
import ClassicalFPP.SelectedLowestTypeNormalization
import ClassicalFPP.SelectedDetectingDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the compact realization, suppose a real deformation direction acts
at evaluation by a real scalar. If the reference form is obtained by a
linear functional on the compact coefficient functions, then the
deformation is symmetric for that form. -/
theorem moving_action_symmetric_of_coefficient_functional
    {K g V E : Type*} [Group K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (π : Representation ℂ K V) (D : g → Module.End ℂ V)
    (a : K → g → g) (z : g → ℝ) (ε : V →ₗ[ℂ] E)
    (hcov : ∀ k Y v, π k (D Y v) = D (a k Y) (π k v))
    (he : ∀ Y v, ε (D Y v) = (z Y : ℂ) • ε v)
    (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (Λ : (K → ℂ) →ₗ[ℂ] ℂ)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ v w, H v w = Λ (fun k ↦ b (ε (π k v)) (ε (π k w))))
    (Y : g) (v w : V) : H (D Y v) w = H v (D Y w) := by
  rw [hH, hH]
  apply congrArg Λ
  funext k
  rw [hcov, hcov, he, he, map_smulₛₗ, LinearMap.smul_apply, map_smul]
  rw [Complex.conj_ofReal]

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, by simp⟩ : Ray)

private local instance algebraicDeformationSubmoduleGroup
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (kV : Representation ℂ K V) (S : Subrepresentation kV) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

variable {V g₀ F L : Type*} {K : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (kV : Representation ℂ K V) [IsSemisimpleRepresentation kV]
    (μ : Representation ℂ K L) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (hm : Module.finrank ℂ (μ.IntertwiningMap kV) = 1)
    (H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs₀ : H₀.IsSymm) (hp₀ : ∀ v, v ≠ 0 → 0 < (H₀ v v).re)
    (hk₀ : ∀ k x y, H₀ (kV k x) (kV k y) = H₀ x y)
    (bμ : L →ₗ⋆[ℂ] L →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ v, v ≠ 0 → 0 < (bμ v v).re)
    (hiμ : ∀ k x y, bμ (μ k x) (μ k y) = bμ x y)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ (τ k x) (τ k y) = bτ x y)
    (ρ : Ray → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) →ₐ[ℂ] Module.End ℂ V)
    (constant Δ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ V)
    (ha : ∀ t X, ρ t (ι ℂ X) = constant X + (t.val : ℂ) • Δ X)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g₀))
    {J : Ray → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]
    (κ : ∀ t, Representation ℂ K (J t)) [∀ t, IsSemisimpleRepresentation (κ t)]
    (σ : ∀ t, (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (hc : ∀ t k X v, κ t k (σ t X v) = σ t (α k X) (κ t k v))
    (N : Ray → Subrepresentation kV)
    (q : ∀ t, (N t).toRepresentation.IntertwiningMap (κ t))
    (hSurj : ∀ t, Function.Surjective (q t))
    (hOccurs : ∀ t, Occurs μ (κ t))
    (hj : ∀ t (v : isotypic μ kV), v.val ∈ (N t).toSubmodule)
    (hN : ∀ t D x, x ∈ (N t).toSubmodule → ρ t D x ∈ (N t).toSubmodule)
    (hq : ∀ t D (x : (N t).toSubmodule),
      q t ⟨ρ t D x, hN t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (κ t k x) (κ t k y) = H t x y)
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (hpositiveU : ∀ t (v : isotypic μ kV), v ≠ 0 →
      0 < (H t (q t ⟨v, hj t v⟩) (q t ⟨v, hj t v⟩)).re)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ω : Representation ℂ K W)
    (longOperator : Ray → kV.IntertwiningMap ω)
    (image : ∀ t, (longOperator t).range.toRepresentation.Equiv (κ t))

include hm hs₀ hp₀ hk₀ hsμ hpμ hiμ hsτ hpτ hiτ ha hIr hc hSurj hOccurs hN hq hs hl hH hAdj hpositiveU in
/-- On a fixed compact representation, a symmetric detecting direction and
constant detecting dimension in the selected quotients give the two signs of
Theorem 3.12. The source and selected actions are Lie algebra actions. -/
theorem algebraic_compact_deformation_witnesses_of_constant_dimension
    (Y : g₀) (u : isotypic μ kV) (w : isotypic τ kV)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ w.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    (dim : ℕ) (hdim : ∀ t, FiniteDimensional ℂ (isotypic τ (κ t)) ∧
      Module.finrank ℂ (isotypic τ (κ t)) = dim) :
    (∃ u : isotypic μ kV,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore H₀ hs₀ hp₀
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hinner (x y : V) : ⟪x, y⟫_ℂ = H₀ x y := rfl
  have hU : ∃ v : isotypic μ kV, v ≠ 0 := by
    refine ⟨u, ?_⟩
    intro hu
    apply hne
    simp only [hu, ZeroMemClass.coe_zero, map_zero]
  have hkInner : ∀ k x y,
      ⟪kV k x, kV k y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simpa only [hinner] using hk₀
  have hn (t : Ray) : (H t).Nondegenerate :=
    ⟨hl t, fun x hx ↦ hl t x fun y ↦ (hs t).eq_iff.mpr (hx y)⟩
  choose f hf using hOccurs
  have hNormalization (t : Ray) := exists_normalized_selected_lowest_type
    μ kV (κ t) hm hkInner (N t) (q t) (hSurj t) (f t) (hf t)
    (H t) (hs t) (hn t) (hH t)
  choose hU' r hrScale hnormalized using hNormalization
  let H' := fun t ↦ (r t : ℂ) • H t
  have hnormalized' (t : Ray) (v w : isotypic μ kV) :
      H' t (q t ⟨v, hj t v⟩) (q t ⟨w, hj t w⟩) = ⟪v.val, w.val⟫_ℂ :=
    hnormalized t v w
  have hRe (t : Ray) (x y : J t) : (H' t x y).re = r t * (H t x y).re := by
    simp only [H', LinearMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  obtain ⟨u₀, hu₀⟩ := hU
  have hrpos (t : Ray) : 0 < r t := by
    have hlow := hpositiveU t u₀ hu₀
    have huval : u₀.val ≠ 0 := fun hz ↦ hu₀ (Subtype.ext hz)
    have hpos₀ := hp₀ u₀.val huval
    have heq := congrArg Complex.re (hnormalized' t u₀ u₀)
    rw [hRe, hinner] at heq
    have hmul : 0 < r t * (H t (q t ⟨u₀, hj t u₀⟩) (q t ⟨u₀, hj t u₀⟩)).re :=
      heq.symm ▸ hpos₀
    rcases mul_pos_iff.mp hmul with h | h
    · exact h.1
    · exact False.elim (lt_asymm hlow h.2)
  have hs' (t : Ray) : (H' t).IsSymm := by
    constructor
    intro x y
    change (starRingEnd ℂ) ((r t : ℂ) * H t x y) = (r t : ℂ) * H t y x
    rw [map_mul]
    have hrstar : (starRingEnd ℂ) (r t : ℂ) = (r t : ℂ) := Complex.conj_ofReal (r t)
    rw [hrstar]
    exact congrArg (fun z : ℂ ↦ (r t : ℂ) * z) ((hs t).eq x y)
  have hl' (t : Ray) : (H' t).SeparatingLeft := by
    intro x hx
    apply hl t x
    intro y
    have hxy := hx y
    change (r t : ℂ) * H t x y = 0 at hxy
    exact (mul_eq_zero.mp hxy).resolve_left (Complex.ofReal_ne_zero.mpr (hrScale t))
  have hH' (t : Ray) (k : K) (x y : J t) :
      H' t (κ t k x) (κ t k y) = H' t x y := by
    change (r t : ℂ) * H t (κ t k x) (κ t k y) = (r t : ℂ) * H t x y
    rw [hH]
  have hAdj' (t : Ray) (D) (x y : J t) :
      H' t (lift ℂ (σ t) D x) y =
        H' t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y) := by
    change (r t : ℂ) * H t (lift ℂ (σ t) D x) y = _
    rw [hAdj]
    rfl
  let : ∀ t, FiniteDimensional ℂ (isotypic τ (κ t)) := fun t ↦ (hdim t).1
  obtain ⟨v, hv⟩ := exists_negative_on_selected_compact_family
    τ μ kV bτ hsτ hpτ hiτ bμ hsμ hpμ hiμ
    (by simpa only [hinner] using hk₀) ρ constant Δ ha κ σ hIr (fun k X ↦ α k X) hc
    N q hj hN hq ⟨u₀, hu₀⟩
    dim (fun t ↦ (hdim t).2)
    H' hs' hl' hH' hAdj' hnormalized' Y u w
    (by simpa only [hinner] using hSym) (by simpa only [hinner] using hne)
  refine ⟨⟨u₀, hpositiveU zeroRay u₀ hu₀⟩, v, ?_⟩
  rw [hRe] at hv
  by_contra hnot
  have hnonneg : 0 ≤ (H zeroRay v v).re := le_of_not_gt hnot
  exact not_lt_of_ge (mul_nonneg (hrpos zeroRay).le hnonneg) hv

variable [FiniteDimensional ℂ (τ.IntertwiningMap kV)]

include hm hs₀ hp₀ hk₀ hsμ hpμ hiμ hsτ hpτ hiτ ha hIr hc hSurj hOccurs hN hq hs hl hH hAdj hpositiveU image in
/-- The two signs from Theorem 3.12 when the fixed intermediate factor
and an injective complementary factor provide the detecting dimension. -/
theorem algebraic_compact_deformation_witnesses_of_fixed_intertwiner
    (Y : g₀) (u : isotypic μ kV) (w : isotypic τ kV)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ w.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B₀ : (τ.IntertwiningMap kV) →ₗ[ℂ] M)
    (complement : Ray → M →ₗ[ℂ] (τ.IntertwiningMap ω))
    (hfactor : ∀ t, IntertwiningMap.llcomp τ kV ω (longOperator t) =
      (complement t).comp B₀)
    (injective : ∀ t, Set.InjOn (complement t) B₀.range) :
    (∃ u : isotypic μ kV,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  exact algebraic_compact_deformation_witnesses_of_constant_dimension kV μ τ hm H₀ hs₀ hp₀ hk₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α κ σ hIr hc N q hSurj hOccurs hj hN hq
    H hs hl hH hAdj hpositiveU Y u w hSym hne _
    (selected_detecting_dimension_constant τ κ
      (fun t ↦ IntertwiningMap.llcomp τ kV ω (longOperator t)) B₀ complement
      (fun t ↦ selectedImageMultiplicityEquiv τ (longOperator t) (image t)) hfactor injective)

include hm hs₀ hp₀ hk₀ hsμ hpμ hiμ hsτ hpτ hiτ ha hIr hc hSurj hOccurs hN hq hs hl hH hAdj hpositiveU image in
/-- The same deformation argument applies when the fixed intermediate
factor is computed after sorting both compact multiplicity spaces. -/
theorem algebraic_compact_deformation_witnesses_of_sorted_intertwiner
    (Y : g₀) (u : isotypic μ kV) (w : isotypic τ kV)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ w.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    {M N' L' : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N'] [Module ℂ N'] [AddCommGroup L'] [Module ℂ L']
    (R : Ray → (τ.IntertwiningMap kV) ≃ₗ[ℂ] M)
    (S : Ray → (τ.IntertwiningMap ω) ≃ₗ[ℂ] L')
    (fixed : M →ₗ[ℂ] N') (complement : Ray → N' →ₗ[ℂ] L')
    (hfactor : ∀ t, (S t).toLinearMap.comp (IntertwiningMap.llcomp τ kV ω (longOperator t)) =
      (complement t).comp (fixed.comp (R t).toLinearMap))
    (hinj : ∀ t, Set.InjOn (complement t) fixed.range) :
    (∃ u : isotypic μ kV,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  exact algebraic_compact_deformation_witnesses_of_constant_dimension kV μ τ hm H₀ hs₀ hp₀ hk₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α κ σ hIr hc N q hSurj hOccurs hj hN hq
    H hs hl hH hAdj hpositiveU Y u w hSym hne _ (fun t ↦
      ClassicalFPP.selected_detecting_dimension_of_sorted_factorization τ (κ t) _ fixed (complement t)
        (R t) (S t) (selectedImageMultiplicityEquiv τ (longOperator t) (image t))
        (hfactor t) (hinj t))

end ClassicalFPP.SectionThree
