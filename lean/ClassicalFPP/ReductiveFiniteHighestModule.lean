import ClassicalFPP.ReductiveHighestWeightOrbit
import ClassicalFPP.SemisimpleRootPowerPresentation
import ClassicalFPP.SemisimpleHighestProjection

/-! Extension of an irreducible module from the derived ideal by a scalar central action. -/

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData TauCeti

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [HasCentralRadical ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "S" => derivedSeries ℂ g 1
local notation "b" => h.comap (S).incl
local notation "Z" => center ℂ g
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h
local instance : IsKilling ℂ S := Langlands.RealCoveringGroups.isKilling_derivedSeries

set_option backward.isDefEq.respectTransparency false in
/-- Extending the derived action by the restriction of the prescribed
weight to the centre gives an irreducible module of the full Cartan
weight. -/
theorem exists_reductiveHighestExtension
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule S V] [LieModule ℂ S V]
    [LieModule.IsIrreducible ℂ S V]
    (H : h) (Hₛ : b) (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H)
    (μ : Module.Dual ℂ h) (v : V)
    (hv : IsHighestWeightVector (b) (positiveRootSubalgebra (b) Hₛ)
      (μ.comp (derivedCartanIncl h)) v) :
    ∃ ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V,
      (∀ X : S, ρ (X : g) = LieModule.toEnd ℂ S V X) ∧
      (∀ z : Z, ρ (z : g) = μ ⟨z.val, center_le_of_isCartanSubalgebra h z.property⟩ • LinearMap.id) ∧
      letI := LieRingModule.compLieHom V ρ
      letI := LieModule.compLieHom V ρ
      LieModule.IsIrreducible ℂ g V ∧ IsHighestWeightVector h (positiveRootSubalgebra h H) μ v := by
  classical
  obtain ⟨q, _, hq⟩ := exists_lieEquiv_prod_of_isCompl_ideals Z S
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries _ _))
  let iZ : Z →ₗ[ℂ] h :=
    { toFun := fun z ↦ ⟨z.val, center_le_of_isCartanSubalgebra h z.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let a : Z →ₗ[ℂ] Module.End ℂ V :=
    (LinearMap.toSpanSingleton ℂ (Module.End ℂ V) LinearMap.id).comp (μ.comp iZ)
  let d := LieModule.toEnd ℂ S V
  have hac (z : Z) (F : Module.End ℂ V) : ⁅a z, F⁆ = 0 := by
    apply LinearMap.ext
    intro t
    change μ (iZ z) • F t - F (μ (iZ z) • t) = 0
    rw [map_smul, sub_self]
  let σ : Z × S →ₗ⁅ℂ⁆ Module.End ℂ V :=
    { toLinearMap := a.comp (LinearMap.fst ℂ Z S) + d.toLinearMap.comp (LinearMap.snd ℂ Z S)
      map_lie' := fun {x y} ↦ by
        change a ⁅x.1, y.1⁆ + d ⁅x.2, y.2⁆ = ⁅a x.1 + d x.2, a y.1 + d y.2⁆
        have hz : ⁅x.1, y.1⁆ = 0 := Subtype.ext
          ((mem_maxTrivSubmodule ℂ g g y.1.val).mp y.1.property x.1.val)
        rw [hz, map_zero, zero_add, d.map_lie, add_lie, lie_add, lie_add,
          hac, hac, ← lie_skew (d x.2) (a y.1), hac, neg_zero, add_zero, zero_add, zero_add] }
  let ρ := σ.comp q.symm.toLieHom
  have hρD (x : S) : ρ (x : g) = d x := by
    have heq : q.symm (x : g) = (0, x) := by
      apply q.injective
      change q (q.symm (x : g)) = q (0, x)
      rw [q.apply_symm_apply, hq]
      simp
    change σ (q.symm (x : g)) = d x
    rw [heq]
    change a 0 + d x = d x
    rw [map_zero, zero_add]
  have hρZ (z : Z) : ρ (z : g) = μ (iZ z) • LinearMap.id := by
    have heq : q.symm (z : g) = (z, 0) := by
      apply q.injective
      change q (q.symm (z : g)) = q (z, 0)
      rw [q.apply_symm_apply, hq]
      simp
    change σ (q.symm (z : g)) = _
    rw [heq]
    change a z + d 0 = _
    rw [map_zero, add_zero]
    rfl
  refine ⟨ρ, hρD, hρZ, ?_⟩
  letI := LieRingModule.compLieHom V ρ
  letI := LieModule.compLieHom V ρ
  letI : Nontrivial V := nontrivial_of_ne v 0 hv.1
  constructor
  · refine LieModule.IsIrreducible.mk (fun L hL ↦ ?_)
    let Lₛ : LieSubmodule ℂ S V :=
      { L.toSubmodule with
        lie_mem := fun {x t} ht ↦ by
          change d x t ∈ L
          rw [← hρD]
          exact L.lie_mem (x := (x : g)) ht }
    have htop : Lₛ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Lₛ).resolve_left (fun hz ↦
      hL (LieSubmodule.toSubmodule_injective
        (congrArg (fun W : LieSubmodule ℂ S V ↦ W.toSubmodule) hz)))
    exact LieSubmodule.toSubmodule_injective
      (congrArg (fun W : LieSubmodule ℂ S V ↦ W.toSubmodule) htop)
  · refine ⟨hv.1, (LieModule.mem_weightSpace _ _).mpr fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨z, hz, y, hy, hxy⟩ := exists_mem_center_add_mem_cartan_comap h S
        center_sup_derived_toSubmodule x
      let z' : Z := ⟨z, hz⟩
      let y' : b := ⟨y, hy⟩
      have hsum : x = iZ z' + derivedCartanIncl h y' := Subtype.ext hxy
      change ρ (x : g) v = μ x • v
      rw [hsum]
      change ρ ((z' : g) + ((y' : S) : g)) v = μ (iZ z' + derivedCartanIncl h y') • v
      rw [map_add, LinearMap.add_apply, hρZ, hρD,
        LinearMap.smul_apply, LinearMap.id_apply, map_add, add_smul]
      congr 1
      exact (LieModule.mem_weightSpace _ _).mp hv.2.1 y'
    · have hp : (positiveRootSubalgebra (b) Hₛ).map (S).incl = positiveRootSubalgebra h H :=
        derivedPositive_map_eq h H Hₛ e he heH
      obtain ⟨y, hy, rfl⟩ := hp.symm ▸ hx
      change ρ (y : g) v = 0
      rw [hρD]
      exact hv.2.2 y hy

/-- The projection to the irreducible summand of the specified highest
weight is equivariant for the reductive algebra if the centre acts
through the restriction of that weight on the whole source. -/
theorem exists_reductive_lieHom_map_highestWeightVector
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule g V] [LieModule ℂ g V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [LieRingModule g W] [LieModule ℂ g W] [LieModule.IsIrreducible ℂ g W]
    (H : h) (Hₛ : b) (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H)
    (hreg : ∀ α : (b).root, (α.1 Hₛ).re ≠ 0)
    (μ : Module.Dual ℂ h) (v : V) (w : W)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) μ v)
    (hw : IsHighestWeightVector h (positiveRootSubalgebra h H) μ w)
    (hZ : ∀ (z : Z) (x : V), ⁅(z : g), x⁆ =
      μ ⟨z.val, center_le_of_isCartanSubalgebra h z.property⟩ • x) :
    ∃ f : V →ₗ⁅ℂ,g⁆ W, f v = w := by
  letI : LieRingModule S V := LieRingModule.compLieHom V (S).incl
  letI : LieModule ℂ S V := LieModule.compLieHom V (S).incl
  letI : LieRingModule S W := LieRingModule.compLieHom W (S).incl
  letI : LieModule ℂ S W := LieModule.compLieHom W (S).incl
  letI : LieModule.IsIrreducible ℂ S W := isIrreducible_restrict_derivedSeries ℂ g W
  let p := positiveRootSubalgebra (b) Hₛ
  have hmap : p.map (S).incl = positiveRootSubalgebra h H :=
    derivedPositive_map_eq h H Hₛ e he heH
  have hp (x : S) (hx : x ∈ p) : (x : g) ∈ positiveRootSubalgebra h H :=
    hmap ▸ (show (x : g) ∈ p.map (S).incl from ⟨x, hx, rfl⟩)
  have hvₛ : IsHighestWeightVector (b) p (μ.comp (derivedCartanIncl h)) v :=
    ⟨hv.1, (LieModule.mem_weightSpace _ _).mpr
      (fun t ↦ (LieModule.mem_weightSpace _ _).mp hv.2.1 (derivedCartanIncl h t)),
      fun x hx ↦ hv.2.2 x (hp x hx)⟩
  have hwₛ : IsHighestWeightVector (b) p (μ.comp (derivedCartanIncl h)) w :=
    ⟨hw.1, (LieModule.mem_weightSpace _ _).mpr
      (fun t ↦ (LieModule.mem_weightSpace _ _).mp hw.2.1 (derivedCartanIncl h t)),
      fun x hx ↦ hw.2.2 x (hp x hx)⟩
  obtain ⟨f, hf⟩ := exists_lieHom_map_highestWeightVector (b) Hₛ hreg _ v w hvₛ hwₛ
  have hZ' (z : Z) (y : W) : ⁅(z : g), y⁆ =
      μ ⟨z.val, center_le_of_isCartanSubalgebra h z.property⟩ • y := by
    let z' : h := ⟨z.val, center_le_of_isCartanSubalgebra h z.property⟩
    have hc : centralWeight ℂ g W z = μ z' := smul_left_injective ℂ hw.1
      ((lie_eq_centralWeight_smul ℂ g W z w).symm.trans
        ((LieModule.mem_weightSpace _ _).mp hw.2.1 z'))
    exact (lie_eq_centralWeight_smul ℂ g W z y).trans (by rw [hc])
  refine ⟨{ toLinearMap := f.toLinearMap, map_lie' := fun {x t} ↦ ?_ }, hf⟩
  exact map_lie_of_forall_center_of_forall_derivedSeries ℂ g f.toLinearMap
    (fun z hz y ↦ by rw [hZ ⟨z, hz⟩, hZ' ⟨z, hz⟩, map_smul])
    (fun z hz y ↦ f.map_lie ⟨z, hz⟩ y) x t

end ClassicalFPP.PositiveCartan
