import ClassicalFPP.SectionTenExact

/-! Descent of finite multiplicities and the Harish–Chandra condition. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen.CentralQuotient

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} {r : J.CompactMap H}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (q : CentralQuotient r)

/-- Invariant subspaces are unchanged under a surjective homomorphism. -/
def subspaces (q : CentralQuotient r) (ρ : Representation ℂ K W) :
    Subrepresentation (ρ.comp r.hom) ≃o Subrepresentation ρ where
  toFun S := ⟨S.toSubmodule, fun k ↦ by
    obtain ⟨x,rfl⟩ := q.surjective k
    exact S.apply_mem_toSubmodule x⟩
  invFun S := ⟨S.toSubmodule, fun x ↦ S.apply_mem_toSubmodule (r.hom x)⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

include q in
theorem irreducible (ρ : Representation ℂ K W) :
    Representation.IsIrreducible (ρ.comp r.hom) ↔ Representation.IsIrreducible ρ :=
  OrderIso.isSimpleOrder_iff (q.subspaces ρ)

include q in
theorem rational [Module.Finite ℂ W] (ρ : Representation ℂ K W) :
    J.group.IsRational (ρ.comp r.hom) ↔ H.group.IsRational ρ := by
  constructor
  · intro h
    refine ⟨fun v ↦ ⟨⊤,by trivial,inferInstance⟩,fun v f ↦ ?_⟩
    obtain ⟨b,hb⟩ := h.2 v f
    obtain ⟨a,rfl⟩ := q.functions b (by
      intro k y
      simp only [hb, MonoidHom.comp_apply, map_mul, show r.hom y.val = 1 from y.property,
        map_one, mul_one])
    refine ⟨a,fun k ↦ ?_⟩
    obtain ⟨j,rfl⟩ := q.surjective k
    rw [← r.pullback]
    exact hb j
  intro h
  refine ⟨fun v ↦ ⟨⊤,by trivial,inferInstance⟩,fun v f ↦ ?_⟩
  obtain ⟨a,ha⟩ := h.2 v f
  exact ⟨r.coordinate a,fun k ↦ (DFunLike.congr_fun (r.pullback k) a).trans (ha (r.hom k))⟩

include q in
theorem descend_type (τ : Representation ℂ L W)
    (hk : ∀ z : r.hom.ker, ∀ v, τ z.val v = v) :
    ∃ ρ : Representation ℂ K W, ρ.comp r.hom = τ := by
  have he : r.hom.ker ≤ τ.ker := by
    intro y hy
    exact LinearMap.ext (hk ⟨y,hy⟩)
  obtain ⟨σ,hσ,_⟩ := (centralKernel_descent r.hom.ker τ).mpr he
  let e := QuotientGroup.quotientKerEquivOfSurjective r.hom q.surjective
  refine ⟨σ.comp e.symm.toMonoidHom,MonoidHom.ext fun k ↦ ?_⟩
  change σ (e.symm (e (QuotientGroup.mk' r.hom.ker k))) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun hσ k

include q in
theorem multiplicities (ρ : Representation ℂ K W) :
    J.group.FiniteMultiplicities (ρ.comp r.hom) ↔ H.group.FiniteMultiplicities ρ := by
  constructor
  · intro h V _ _ _ τ hτ ht
    have := h V (τ.comp r.hom) ((q.rational τ).mpr hτ) ((q.irreducible τ).mpr ht)
    exact Module.Finite.equiv (inflationHomEquiv r.hom q.surjective τ ρ)
  intro h V _ _ _ τ hτ ht
  by_cases ho : ∃ f : τ.IntertwiningMap (ρ.comp r.hom), f ≠ 0
  · obtain ⟨f,hf⟩ := ho
    have hi := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
    have hk (z : r.hom.ker) (v : V) : τ z.val v = v := by
      apply hi
      rw [f.isIntertwining τ (ρ.comp r.hom) z.val, MonoidHom.comp_apply,
        show r.hom z.val = 1 from z.property, map_one]
      rfl
    obtain ⟨σ, rfl⟩ := q.descend_type τ hk
    have := h V σ ((q.rational σ).mp hτ) ((q.irreducible σ).mp ht)
    exact Module.Finite.equiv (inflationHomEquiv r.hom q.surjective σ ρ).symm
  push Not at ho
  exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] τ.IntertwiningMap (ρ.comp r.hom))
    (fun f ↦ ⟨0,(ho f).symm⟩)

include q in
theorem harishChandra_iff (X : GK.{0} H) :
    harishChandra J (r.restrict.obj X) ↔ harishChandra H X := by
  rw [GK.isHC_iff, GK.isHC_iff]
  exact ⟨fun h ↦ ⟨X.isGK,(q.multiplicities X.compactAction).mp h.2.1,h.2.2⟩,
    fun h ↦ ⟨(r.restrict.obj X).isGK,(q.multiplicities X.compactAction).mpr h.2.1,h.2.2⟩⟩

end ClassicalFPP.SectionTen.CentralQuotient
