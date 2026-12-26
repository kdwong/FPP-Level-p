import ClassicalFPP.ReductiveHighestWeightOrbit
import ClassicalFPP.SemisimpleHighestTensorShift
import ClassicalFPP.SectionFiveLowestRootPowers

/-! A prescribed reductive Cartan weight in a highest tensor. -/

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData TauCeti
open scoped TensorProduct

namespace ClassicalFPP.PositiveCartan

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [HasCentralRadical ℂ g]
  [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [LieRingModule g M] [LieModule ℂ g M]
  [LieModule.IsIrreducible ℂ g M]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] [LieRingModule g E] [LieModule ℂ g E]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "S" => derivedSeries ℂ g 1
local notation "b" => h.comap (S).incl
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h
local instance : IsKilling ℂ S := Langlands.RealCoveringGroups.isKilling_derivedSeries

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If the simple-coroot values of the first highest weight are sufficiently
large, the sum of that highest weight and any specified weight of the
second factor occurs as a highest weight of the tensor product. The
argument retains the full reductive Cartan, including the centre. -/
theorem exists_reductiveHighestTensor_of_largeWeight
    (H : h) (Hₛ : b) (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H)
    (hreg : ∀ α : (b).root, (α.1 Hₛ).re ≠ 0)
    (pbase nbase : (IsKilling.rootSystem b).Base)
    (hpbase : ∀ α : (b).root, pbase.IsPos α ↔ 0 < (α.1 Hₛ).re)
    (hnbase : ∀ α : (b).root, nbase.IsPos α ↔ 0 < (α.1 (-Hₛ)).re)
    («λ» ν : Module.Dual ℂ h)
    (m : pbase.support → ℕ) (k : nbase.support → ℕ)
    (hm : ∀ i, «λ» (derivedCartanIncl h (IsKilling.coroot i.val.val)) = (m i : ℂ))
    (hk : ∀ i, -«λ» (derivedCartanIncl h (IsKilling.coroot i.val.val)) = (k i : ℂ))
    (hklarge : ∀ i, Module.finrank ℂ E ≤ k i + 1)
    (v : M) (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) «λ» v)
    (w : E) (hw : w ≠ 0) (hwν : ∀ t : h, ⁅(t : g), w⁆ = ν t • w) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector h (positiveRootSubalgebra h H) (ν + «λ») t := by
  let n := positiveRootSubalgebra h H
  let p := positiveRootSubalgebra (b) Hₛ
  letI : LieRingModule S M := LieRingModule.compLieHom M (S).incl
  letI : LieModule ℂ S M := LieModule.compLieHom M (S).incl
  letI : LieRingModule S E := LieRingModule.compLieHom E (S).incl
  letI : LieModule ℂ S E := LieModule.compLieHom E (S).incl
  letI : LieModule.IsIrreducible ℂ S M := isIrreducible_restrict_derivedSeries ℂ g M
  have hmap : p.map (S).incl = n := derivedPositive_map_eq h H Hₛ e he heH
  have hp_in (X : S) (hX : X ∈ p) : (X : g) ∈ n :=
    hmap ▸ (show (X : g) ∈ p.map (S).incl from ⟨X, hX, rfl⟩)
  have hvₛ : IsHighestWeightVector (b) p («λ».comp (derivedCartanIncl h)) v :=
    ⟨hv.1, (LieModule.mem_weightSpace _ _).mpr
      (fun t ↦ (LieModule.mem_weightSpace _ _).mp hv.2.1 (derivedCartanIncl h t)),
      fun X hX ↦ hv.2.2 X (hp_in X hX)⟩
  obtain ⟨φ, _, hφ⟩ := exists_oppositeHighestDual_of_dominantHighest
    (b) Hₛ hreg pbase hpbase («λ».comp (derivedCartanIncl h)) m hm v hvₛ
  have hnegreg (α : (b).root) : (α.1 (-Hₛ)).re ≠ 0 := by
    rw [map_neg, Complex.neg_re]
    exact neg_ne_zero.mpr (hreg α)
  obtain ⟨t, ht, htφ⟩ := exists_highestTensor_of_weight_of_large_oppositeWeight
    (b) (-Hₛ) hnegreg nbase hnbase (-(«λ».comp (derivedCartanIncl h))) (ν.comp (derivedCartanIncl h))
    k hk hklarge φ hφ w hw (fun t ↦ hwν (derivedCartanIncl h t))
  let f := SectionFive.tensorDualHomLinearEquiv M E t
  have hf : f φ = w := htφ
  have hcov (X : g) (hX : X ∈ n) (ψ : Module.Dual ℂ M) : ⁅X, f ψ⁆ = f ⁅X, ψ⁆ := by
    obtain ⟨Y, hY, rfl⟩ := hmap.symm ▸ hX
    have hY' : Y ∈ p := hY
    have hz : ⁅Y, t⁆ = 0 := ht.2.2 Y (by simpa only [neg_neg] using hY')
    let a := SectionFive.tensorDualHomLieEquiv (g := S) (M := M) (E := E)
    have heq := a.map_lie Y t
    rw [hz, map_zero] at heq
    have heψ := congrArg (fun F : Module.Dual ℂ M →ₗ[ℂ] E ↦ F ψ) heq
    change 0 = ⁅(Y : g), f ψ⁆ - f ⁅(Y : g), ψ⁆ at heψ
    exact sub_eq_zero.mp heψ.symm
  have hφH (x : h) : ⁅(x : g), φ⁆ = (-«λ») x • φ := by
    obtain ⟨z, hz, y, hy, hxy⟩ := exists_mem_center_add_mem_cartan_comap h S
      center_sup_derived_toSubmodule x
    let z' : h := ⟨z, center_le_of_isCartanSubalgebra h hz⟩
    let y' : b := ⟨y, hy⟩
    have hsum : x = z' + derivedCartanIncl h y' := Subtype.ext hxy
    have hzv : ⁅z, v⁆ = «λ» z' • v := (LieModule.mem_weightSpace _ _).mp hv.2.1 z'
    have hscalar (t : M) : ⁅z, t⁆ = «λ» z' • t := by
      let c : center ℂ g := ⟨z, hz⟩
      have hc : centralWeight ℂ g M c = «λ» z' := smul_left_injective ℂ hv.1
        ((lie_eq_centralWeight_smul ℂ g M c v).symm.trans hzv)
      exact (lie_eq_centralWeight_smul ℂ g M c t).trans (by rw [hc])
    have hφz : ⁅z, φ⁆ = (-«λ») z' • φ := by
      apply LinearMap.ext
      intro t
      simp only [Module.Dual.lie_apply, hscalar, map_smul, LinearMap.smul_apply,
        LinearMap.neg_apply, neg_smul]
    have hφy : ⁅(y : g), φ⁆ = (-«λ») (derivedCartanIncl h y') • φ :=
      (LieModule.mem_weightSpace _ _).mp hφ.2.1 y'
    rw [hsum]
    change ⁅z + (y : g), φ⁆ = (-«λ») (z' + derivedCartanIncl h y') • φ
    rw [add_lie, hφz, hφy, ← add_smul, map_add]
  have hgenₛ : LieSubmodule.lieSpan ℂ p {φ} = ⊤ := by
    letI := SectionFive.dual_lie_irreducible (k := ℂ) (g := S) (V := M)
    apply SectionFive.lowest_positive_cyclic (b) Hₛ hreg («λ».comp (derivedCartanIncl h)) φ hφ.1
    · exact (LieModule.mem_weightSpace _ _).mp hφ.2.1
    · exact fun X ↦ hφ.2.2 X X.property
  let N := LieSubmodule.lieSpan ℂ n {φ}
  let Nₛ : LieSubmodule ℂ p (Module.Dual ℂ M) :=
    { N.toSubmodule with
      lie_mem := fun {X ψ} hψ ↦ N.lie_mem (x := ⟨(X.val : g), hp_in X.val X.property⟩) hψ }
  have hle : LieSubmodule.lieSpan ℂ p {φ} ≤ Nₛ :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (show φ ∈ N from LieSubmodule.subset_lieSpan (Set.mem_singleton φ)))
  have hgen : N = ⊤ := top_unique fun ψ _ ↦
    hle (hgenₛ.symm ▸ LieSubmodule.mem_top ψ)
  have hnorm (Y : h) (X : g) (hX : X ∈ n) : ⁅(Y : g), X⁆ ∈ n := by
    let N₀ : LieSubmodule ℂ h g := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H).re),
      rootSpace h (a : h → ℂ)
    exact N₀.lie_mem (x := Y) (show X ∈ N₀ from hX)
  obtain ⟨t', ht', _⟩ := SectionFive.exists_tensor_highestWeight_with_coefficient h n
    (-«λ») ν φ hgen hnorm f (hf.symm ▸ hw) hcov hφH (fun Y ↦ hf.symm ▸ hwν Y)
  exact ⟨t', by simpa only [sub_neg_eq_add] using ht'⟩

/-- Root-power equations on the semisimple derived algebra produce a
highest tensor for the full reductive Cartan, with the specified
coefficient against the given opposite highest dual vector. -/
theorem exists_reductiveHighestTensor_of_oppositeRootPowers
    (H : h) (Hₛ : b) (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H)
    (hreg : ∀ α : (b).root, (α.1 (-Hₛ)).re ≠ 0)
    (base : (IsKilling.rootSystem b).Base)
    (hbase : ∀ α : (b).root, base.IsPos α ↔ 0 < (α.1 (-Hₛ)).re)
    (κ ν : Module.Dual ℂ h) (φ : Module.Dual ℂ M)
    (hφ : IsHighestWeightVector h (positiveRootSubalgebra h (-H)) κ φ)
    (hcyc : LieSubmodule.lieSpan ℂ (positiveRootSubalgebra h H) {φ} = ⊤)
    (w : E) (hw : w ≠ 0) (hwν : ∀ x : h, ⁅(x : g), w⁆ = ν x • w)
    (hpow : ∀ (i : base.support) (m : ℕ),
      κ (derivedCartanIncl h (IsKilling.coroot i.val.val)) = (m : ℂ) →
      ∀ (x : S), x ∈ rootSpace b (-(i.val.val : b → ℂ)) →
        (LieModule.toEnd ℂ g E (x : g) ^ (m + 1)) w = 0) :
    ∃ t : M ⊗[ℂ] E,
      IsHighestWeightVector h (positiveRootSubalgebra h H) (ν - κ) t ∧
      SectionFive.tensorDualHomLinearEquiv M E t φ = w := by
  let N := positiveRootSubalgebra h H
  let p := positiveRootSubalgebra b Hₛ
  letI := SectionFive.dual_lie_irreducible (k := ℂ) (g := g) (V := M)
  letI : LieRingModule S M := LieRingModule.compLieHom M (S).incl
  letI : LieModule ℂ S M := LieModule.compLieHom M (S).incl
  letI : LieRingModule S E := LieRingModule.compLieHom E (S).incl
  letI : LieModule ℂ S E := LieModule.compLieHom E (S).incl
  letI : LieModule.IsIrreducible ℂ S (Module.Dual ℂ M) :=
    isIrreducible_restrict_derivedSeries ℂ g (Module.Dual ℂ M)
  have hmap : p.map (S).incl = N := derivedPositive_map_eq h H Hₛ e he heH
  have hmapNeg := derivedPositive_map_eq h (-H) (-Hₛ) e he
    (fun α ↦ by rw [map_neg, map_neg, heH α])
  have hφs : IsHighestWeightVector b (positiveRootSubalgebra b (-Hₛ))
      (κ.comp (derivedCartanIncl h)) φ := by
    refine ⟨hφ.1, (LieModule.mem_weightSpace _ _).mpr (fun t ↦
      (LieModule.mem_weightSpace _ _).mp hφ.2.1 (derivedCartanIncl h t)), ?_⟩
    intro x hx
    apply hφ.2.2
    exact hmapNeg ▸ (show (x : g) ∈ (positiveRootSubalgebra b (-Hₛ)).map (S).incl from ⟨x, hx, rfl⟩)
  have hm (i : base.support) : ∃ m : ℕ,
      κ (derivedCartanIncl h (IsKilling.coroot i.val.val)) = (m : ℂ) := by
    have hi : i.val.val.IsNonZero := LieSubalgebra.isNonZero_coe_root i.val
    obtain ⟨a, X, Y, htr, hX, hY⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
    have ha : a = (IsKilling.coroot i.val.val : S) := htr.h_eq_coroot hi hX hY
    have hp : (X : S) ∈ positiveRootSubalgebra b (-Hₛ) :=
      LieSubmodule.mem_iSup_of_mem i.val.val.toLinear
        (LieSubmodule.mem_iSup_of_mem ((hbase i.val).mp (base.isPos_of_mem_support i.property)) hX)
    have hv : htr.HasPrimitiveVectorWith φ (κ (derivedCartanIncl h (IsKilling.coroot i.val.val))) :=
      ⟨hφs.1, by rw [ha]; exact (LieModule.mem_weightSpace _ _).mp hφs.2.1 _, hφs.2.2 X hp⟩
    exact hv.exists_nat
  choose m hm using hm
  obtain ⟨F, hF, hpres⟩ := exists_simpleRoot_power_presentation b (-Hₛ) hreg base hbase
    (κ.comp (derivedCartanIncl h)) m hm φ hφs
  let p' := positiveRootSubalgebra b (- -Hₛ)
  have hnorm' (Y : b) (X : S) (hX : X ∈ p') : ⁅(Y : S), X⁆ ∈ p' := by
    let P' : LieSubmodule ℂ b S := ⨆ a : Module.Dual ℂ b, ⨆ (_ : 0 < (a (- -Hₛ)).re),
      rootSpace b (a : b → ℂ)
    exact P'.lie_mem (x := Y) (show X ∈ P' from hX)
  have hFpow (i : base.support) :
      (LieModule.toEnd ℂ S E (F i : S) ^ (m i + 1)) w = 0 :=
    hpow i (m i) (hm i) (F i) (hF i).2
  obtain ⟨t, ht, htφ⟩ := exists_tensor_highestWeight_of_positivePowerPresentation
    b p' F (fun i ↦ m i + 1) (κ.comp (derivedCartanIncl h)) (ν.comp (derivedCartanIncl h))
    φ w hw hnorm' ((LieModule.mem_weightSpace _ _).mp hφs.2.1)
    (fun Y ↦ hwν (derivedCartanIncl h Y)) hFpow hpres
  let f := SectionFive.tensorDualHomLinearEquiv M E t
  have hcov (X : g) (hX : X ∈ N) (ψ : Module.Dual ℂ M) : ⁅X, f ψ⁆ = f ⁅X, ψ⁆ := by
    obtain ⟨Y, hY, rfl⟩ := hmap.symm ▸ hX
    have hY' : Y ∈ p := hY
    have hz : ⁅Y, t⁆ = 0 := ht.2.2 Y (by simpa only [p', p, neg_neg] using hY')
    let a := SectionFive.tensorDualHomLieEquiv (g := S) (M := M) (E := E)
    have he₀ : a ⁅Y, t⁆ = 0 := (congrArg (fun z : M ⊗[ℂ] E ↦ a z) hz).trans (map_zero a)
    have he : 0 = ⁅Y, a t⁆ := he₀.symm.trans (a.map_lie Y t)
    have heψ := congrArg (fun F : Module.Dual ℂ M →ₗ[ℂ] E ↦ F ψ) he
    change 0 = ⁅(Y : g), f ψ⁆ - f ⁅(Y : g), ψ⁆ at heψ
    exact sub_eq_zero.mp heψ.symm
  have hnorm (Y : h) (X : g) (hX : X ∈ N) : ⁅(Y : g), X⁆ ∈ N := by
    let N₀ : LieSubmodule ℂ h g := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H).re),
      rootSpace h (a : h → ℂ)
    exact N₀.lie_mem (x := Y) (show X ∈ N₀ from hX)
  have hf : f φ = w := htφ
  obtain ⟨t', ht', hcoeff⟩ := SectionFive.exists_tensor_highestWeight_with_coefficient h N κ ν φ
    hcyc hnorm f (hf.symm ▸ hw) hcov ((LieModule.mem_weightSpace _ _).mp hφ.2.1)
    (fun Y ↦ hf.symm ▸ hwν Y)
  exact ⟨t', ht', (congrArg (fun u : Module.Dual ℂ M →ₗ[ℂ] E ↦ u φ) hcoeff).trans hf⟩

end ClassicalFPP.PositiveCartan
