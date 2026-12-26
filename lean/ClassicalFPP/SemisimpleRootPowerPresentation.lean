import ClassicalFPP.SemisimpleCompleteReducibility
import ClassicalFPP.SectionFiveHighestIrreducible
import ClassicalFPP.SectionFiveHighestEquivalence
import ClassicalFPP.SectionFiveVermaDual
import ClassicalFPP.SectionFiveVermaRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DominantVermaQuotient

/-! Simple-root relations for finite-dimensional highest-weight modules. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero finite-dimensional Verma quotient is irreducible. Indeed,
Weyl complete reducibility and the one-dimensional highest line force
the cyclic generator to lie in one summand of any complementary pair. -/
theorem finite_verma_quotient_lieIrreducible
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (N : Submodule U (compactLieInducedModule b d))
    [Module.Finite ℂ (compactLieInducedModule b d ⧸ N)]
    (hv : N.mkQ (compactLieInducedGenerator b d 1) ≠ 0) :
    let V := compactLieInducedModule b d ⧸ N
    letI := asLieRingModule ℂ g V
    letI := asLieModule ℂ g V
    LieModule.IsIrreducible ℂ g V := by
  intro V
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  let v : V := N.mkQ (compactLieInducedGenerator b d 1)
  letI : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  let e := lieSubmoduleOrderIso (fun (_ : g) (_ : V) ↦ rfl)
  have hspan : Submodule.span U {v} = ⊤ :=
    SectionFive.verma_quotient_generator_span b d N
  have hvH : ⁅(H : g), v⁆ = χ H • v := by
    change ι (H : g) • v = χ H • v
    have he := SectionFive.verma_quotient_generator_action b d N (h.inclusion hb H)
    rw [hd] at he
    exact he
  have htop (S : LieSubmodule ℂ g V) (hS : v ∈ S) : S = ⊤ := by
    apply e.injective
    rw [map_top]
    have he : v ∈ e S := hS
    exact top_unique (by rw [← hspan]; exact Submodule.span_le.mpr (by simpa using he))
  refine LieModule.IsIrreducible.mk (fun S hS ↦ ?_)
  obtain ⟨T, hST⟩ := TauCeti.HasInvariantOutsideIrreducible.exists_isCompl
    (semisimple_hasInvariantOutsideIrreducible (L := g)) S
  have hmem : v ∈ S ⊔ T := hST.sup_eq_top.symm ▸ LieSubmodule.mem_top v
  obtain ⟨x, hx, y, hy, hxy⟩ := (S.mem_sup T v).mp hmem
  have hsum : (⁅(H : g), x⁆ - χ H • x) + (⁅(H : g), y⁆ - χ H • y) = 0 := by
    rw [sub_add_sub_comm, ← lie_add, ← smul_add, hxy, hvH, sub_self]
  have hdx : ⁅(H : g), x⁆ - χ H • x ∈ S := S.sub_mem (S.lie_mem hx) (S.smul_mem _ hx)
  have hdy : ⁅(H : g), y⁆ - χ H • y ∈ T := T.sub_mem (T.lie_mem hy) (T.smul_mem _ hy)
  have hdxT : ⁅(H : g), x⁆ - χ H • x ∈ T := by
    have he := congrArg Neg.neg (eq_neg_of_add_eq_zero_right hsum)
    rw [neg_neg] at he
    exact he ▸ T.neg_mem hdy
  have hz : ⁅(H : g), x⁆ - χ H • x = 0 :=
    (LieSubmodule.mem_bot _).mp (hST.inf_eq_bot ▸
      (show ⁅(H : g), x⁆ - χ H • x ∈ S ⊓ T from ⟨hdx, hdxT⟩))
  obtain ⟨c, hcx⟩ := SectionFive.verma_quotient_highest_line h b hb H hc d χ hd N x
    (sub_eq_zero.mp hz)
  by_cases hc₀ : c = 0
  · have hx₀ : x = 0 := by rw [hcx, hc₀, zero_smul]
    have hyv : y = v := by simpa only [hx₀, zero_add] using hxy
    have hvT : v ∈ T := hyv ▸ hy
    exact (hS (by simpa only [htop T hvT, inf_top_eq] using hST.inf_eq_bot)).elim
  · apply htop S
    have h := S.smul_mem c⁻¹ hx
    rwa [hcx, smul_smul, inv_mul_cancel₀ hc₀, one_smul] at h

private theorem verma_quotient_isHighestWeightVector
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hp : positiveRootSubalgebra h H ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hd₀ : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0)
    (N : Submodule U (compactLieInducedModule b d))
    (hv : N.mkQ (compactLieInducedGenerator b d 1) ≠ 0) :
    let V := compactLieInducedModule b d ⧸ N
    letI := asLieRingModule ℂ g V
    letI := asLieModule ℂ g V
    IsHighestWeightVector h (positiveRootSubalgebra h H) χ
      (N.mkQ (compactLieInducedGenerator b d 1)) := by
  intro V
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  refine ⟨hv, (LieModule.mem_weightSpace _ _).mpr fun Y ↦ ?_, fun X hx ↦ ?_⟩
  · change ι (Y : g) • N.mkQ (compactLieInducedGenerator b d 1) = _
    have he := SectionFive.verma_quotient_generator_action b d N (h.inclusion hb Y)
    rw [hd] at he
    exact he
  · change ι X • N.mkQ (compactLieInducedGenerator b d 1) = 0
    have he := SectionFive.verma_quotient_generator_action b d N
      ((positiveRootSubalgebra h H).inclusion hp ⟨X, hx⟩)
    rw [hd₀, zero_smul] at he
    exact he

/-- A dominant integral weight of a semisimple Lie algebra is the
highest weight of a finite-dimensional irreducible Lie module. -/
theorem exists_finite_lieIrreducible_of_dominantWeight
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α : h.root, base.IsPos α ↔ 0 < (α.1 H).re)
    (χ : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ)) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (_ : LieRingModule g V) (_ : LieModule ℂ g V) (_ : LieModule.IsIrreducible ℂ g V)
      (v : V), IsHighestWeightVector h (positiveRootSubalgebra h H) χ v := by
  obtain ⟨hb, hp, d, F, hd, hd₀, _, hv, hfin⟩ :=
    exists_nonzero_finite_verma_quotient_of_dominant_weight h H hreg base hbase χ m hm
  let b := nonnegativeRootSubalgebra h H
  let v₀ := compactLieInducedGenerator b d 1
  let N := Submodule.span U (Set.range fun i ↦ (ι (F i : g)) ^ (m i + 1) • v₀)
  let V := compactLieInducedModule b d ⧸ N
  letI : Module.Finite ℂ V := hfin
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  have hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule := by
    simpa only [b, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  letI : LieModule.IsIrreducible ℂ g V :=
    finite_verma_quotient_lieIrreducible h b hb H hc d χ hd N hv
  exact ⟨V, _, _, hfin, _, _, inferInstance, N.mkQ v₀,
    verma_quotient_isHighestWeightVector h b hb H hp d χ hd hd₀ N hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- The opposite highest vector in the dual can be normalized to
take value one on the specified original highest vector. -/
theorem exists_oppositeHighestDual_of_dominantHighest
    {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [LieModule.IsIrreducible ℂ g W]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α : h.root, base.IsPos α ↔ 0 < (α.1 H).re)
    (χ : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ))
    (w : W) (hw : IsHighestWeightVector h (positiveRootSubalgebra h H) χ w) :
    ∃ φ : Module.Dual ℂ W, φ w = 1 ∧
      IsHighestWeightVector h (positiveRootSubalgebra h (-H)) (-χ) φ := by
  obtain ⟨hb, hp, d, F, hd, hd₀, hF, hv, hfin⟩ :=
    exists_nonzero_finite_verma_quotient_of_dominant_weight h H hreg base hbase χ m hm
  let b := nonnegativeRootSubalgebra h H
  let v₀ := compactLieInducedGenerator b d 1
  let N := Submodule.span U (Set.range fun i ↦ (ι (F i : g)) ^ (m i + 1) • v₀)
  let V := compactLieInducedModule b d ⧸ N
  let v : V := N.mkQ v₀
  letI : Module.Finite ℂ V := hfin
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  have hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule := by
    simpa only [b, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  letI : LieModule.IsIrreducible ℂ g V :=
    finite_verma_quotient_lieIrreducible h b hb H hc d χ hd N hv
  have hvhigh : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v :=
    verma_quotient_isHighestWeightVector h b hb H hp d χ hd hd₀ N hv
  obtain ⟨a, ha⟩ := SectionFive.exists_lieModuleEquiv_of_same_root_highestWeight
    h H hreg χ v w hvhigh hw
  have hsing := SectionFive.induced_simpleRoot_power_borel_stable h H hreg base hbase
    χ m hm b hb hp d hd hd₀ (fun i ↦ (F i : g)) (fun i ↦ (hF i).2)
  obtain ⟨ℓ, hℓ, hℓH, hℓN⟩ := SectionFive.exists_verma_quotient_lowest_coefficient
    h b hb H hc d χ hd F m hsing
  let φ := ℓ.comp a.symm.toLinearEquiv.toLinearMap
  have hφ : φ w = 1 := by
    change ℓ (a.symm w) = 1
    rw [← ha, a.symm_apply_apply]
    exact hℓ
  refine ⟨φ, hφ, ?_⟩
  refine ⟨fun hz ↦ one_ne_zero (hφ.symm.trans (by rw [hz, LinearMap.zero_apply])),
    (LieModule.mem_weightSpace _ _).mpr fun Y ↦ ?_, fun X hx ↦ ?_⟩
  · apply LinearMap.ext
    intro t
    change -ℓ (a.symm ⁅(Y : g), t⁆) = (-χ Y) • ℓ (a.symm t)
    have h : a.symm ⁅(Y : g), t⁆ = ⁅(Y : g), a.symm t⁆ := a.symm.map_lie (Y : g) t
    rw [h]
    change -ℓ (ι (Y : g) • a.symm t) = _
    rw [hℓH, neg_smul]
  · apply LinearMap.ext
    intro t
    change -ℓ (a.symm ⁅X, t⁆) = 0
    have h : a.symm ⁅X, t⁆ = ⁅X, a.symm t⁆ := a.symm.map_lie X t
    rw [h]
    change -ℓ (ι X • a.symm t) = 0
    rw [hℓN ⟨X, hx⟩, neg_zero]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On restriction to the opposite nilpotent algebra, the irreducible
module of dominant integral highest weight is the cyclic quotient by the
simple-root power relations. The isomorphism preserves the specified vector. -/
theorem exists_simpleRoot_power_presentation
    {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [LieModule.IsIrreducible ℂ g W]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α : h.root, base.IsPos α ↔ 0 < (α.1 H).re)
    (χ : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ))
    (w : W) (hw : IsHighestWeightVector h (positiveRootSubalgebra h H) χ w) :
    let p := positiveRootSubalgebra h (-H)
    let A := UniversalEnvelopingAlgebra ℂ p
    letI := asModule ℂ p W
    ∃ F : base.support → p,
      (∀ i, F i ≠ 0 ∧ (F i : g) ∈ rootSpace h (-(i.val.val : h → ℂ))) ∧
      let J := Submodule.span A (Set.range fun i ↦ (ι (F i) : A) ^ (m i + 1))
      ∃ e : (A ⧸ J) ≃ₗ[A] W, e (J.mkQ 1) = w := by
  intro p A
  letI := asModule ℂ p W
  obtain ⟨hb, hp, d, F, hd, hd₀, hF, hv, hfin⟩ :=
    exists_nonzero_finite_verma_quotient_of_dominant_weight h H hreg base hbase χ m hm
  let b := nonnegativeRootSubalgebra h H
  let v₀ := compactLieInducedGenerator b d 1
  let N := Submodule.span U (Set.range fun i ↦ (ι (F i : g)) ^ (m i + 1) • v₀)
  let V := compactLieInducedModule b d ⧸ N
  let v : V := N.mkQ v₀
  let J := Submodule.span A (Set.range fun i ↦ (ι (F i) : A) ^ (m i + 1))
  letI : Module.Finite ℂ V := hfin
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  have hc : IsCompl p.toSubmodule b.toSubmodule := by
    simpa only [p, b, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  letI : LieModule.IsIrreducible ℂ g V :=
    finite_verma_quotient_lieIrreducible h b hb H hc d χ hd N hv
  have hvhigh : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v :=
    verma_quotient_isHighestWeightVector h b hb H hp d χ hd hd₀ N hv
  obtain ⟨a, ha⟩ := SectionFive.exists_lieModuleEquiv_of_same_root_highestWeight
    h H hreg χ v w hvhigh hw
  obtain ⟨E, hE, q, hq, hqsmul⟩ := SectionFive.exists_verma_root_power_quotient_equiv
    h H hreg base hbase χ m hm hb hp d hd hd₀ F (fun i ↦ (hF i).2)
  letI := asModule ℂ g W
  letI : IsScalarTower ℂ U W := ⟨fun c r x ↦ by
    change representation ℂ g W (c • r) x = c • representation ℂ g W r x
    exact LinearMap.congr_fun ((representation ℂ g W).toLinearMap.map_smul c r) x⟩
  let aU := lieModuleEquivEquivLinearEquiv
    (fun (_ : g) (_ : V) ↦ rfl) (asModule_ι_smul ℂ g W) a
  have hrestrict (r : A) (x : W) :
      map ℂ p.incl r • x = r • x := by
    change representation ℂ g W (map ℂ p.incl r) x = representation ℂ p W r x
    have he : (representation ℂ g W).comp (map ℂ p.incl) = representation ℂ p W := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      apply LinearMap.ext
      intro y
      change representation ℂ g W (map ℂ p.incl (ι X)) y = representation ℂ p W (ι X) y
      rw [map_ι, representation_ι_apply, representation_ι_apply]
      rfl
    exact congrArg (fun f : A →ₐ[ℂ] Module.End ℂ W ↦ f r x) he
  let f : (A ⧸ J) →ₗ[A] W :=
    { toFun := fun x ↦ a (q x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        change aU (q (r • x)) = r • aU (q x)
        rw [hqsmul, map_smul, hrestrict] }
  refine ⟨F, hF, LinearEquiv.ofBijective f (a.toLinearEquiv.bijective.comp q.bijective), ?_⟩
  change a (q (J.mkQ 1)) = w
  have hE₀ : E 1 = v₀ := (hE 1).trans (by rw [map_one, one_smul])
  have hq₀ : q (J.mkQ 1) = v := (hq 1).trans (congrArg N.mkQ hE₀)
  exact (congrArg a hq₀).trans ha

end ClassicalFPP
