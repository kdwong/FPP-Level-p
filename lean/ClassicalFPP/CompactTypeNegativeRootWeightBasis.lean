import ClassicalFPP.CompactHighestGrading

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "K" => P.k
local notation "N" => positiveRootSubalgebra D.h (-D.positiveElement)
local notation "B₀" => nonnegativeRootSubalgebra D.h D.positiveElement
local notation "Neg" => {α : D.h.root // (α.1 D.positiveElement).re < 0}

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact type has a joint Cartan eigenbasis whose weights are
obtained from its highest weight by sums of negative compact roots. -/
theorem exists_compactType_negativeRootWeightBasis
    (T : Representations.{u} (P.compactLiePair C.ambientPoints)) (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : K) v = η H • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : K) v = 0) :
    ∃ (I : Type u) (b : Module.Basis I ℂ T.V) (words : I → List Neg),
      ∀ (i : I) (H : D.h), T.action (H : K) (b i) =
        (η + ((words i).map fun α ↦ α.val.1.toLinear).sum) H • b i := by
  classical
  letI : LieRingModule K T.V := LieRingModule.compLieHom _ T.action
  letI : LieModule ℂ K T.V := LieModule.compLieHom _ T.action
  letI : LieModule.IsIrreducible ℂ K T.V :=
    P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected hT
  let w (l : List Neg) : C.Weight := η + (l.map fun α ↦ α.val.1.toLinear).sum
  let D₀ (l : List Neg) : Submodule ℂ T.V :=
    ⨅ H : D.h, (T.action (H : K)).eigenspace (w l H)
  let A := ⨆ l : List Neg, D₀ l
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let u : LieModule.Weight ℂ D.h K := ⟨a, ha⟩
    have hu : u.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨u, by simpa [LieSubalgebra.root] using hu⟩ he
  have hB (x : K) (hx : x ∈ B₀) : ∃ a : ℂ, ⁅x, v⁆ = a • v := by
    have hh := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hh ▸
      (show x ∈ (B₀).toSubmodule from hx))
    let y₀ : D.h := ⟨y, hy⟩
    refine ⟨η y₀, ?_⟩
    change T.action x v = _
    rw [← hyz, map_add, LinearMap.add_apply, hpos ⟨z, hz⟩, add_zero]
    exact hcart y₀
  have hneg (α : Neg) (x : K) (hx : x ∈ rootSpace D.h (α.val.1 : D.h → ℂ))
      (l : List Neg) (y : T.V) (hy : y ∈ D₀ l) : T.action x y ∈ D₀ (α :: l) := by
    apply (Submodule.mem_iInf _).mpr
    intro H
    apply Module.End.mem_eigenspace_iff.mpr
    have h₁ : ⁅(H : K), x⁆ = α.val.1 H • x :=
      C.compactRootSpace_lie_eq_smul α.val.1.toLinear hx H
    have h₂ := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy H)
    change ⁅(H : K), ⁅x, y⁆⁆ = w (α :: l) H • ⁅x, y⁆
    rw [leibniz_lie, h₁]
    change ⁅α.val.1 H • x, y⁆ + ⁅x, T.action (H : K) y⁆ = _
    rw [h₂, smul_lie, lie_smul, ← add_smul]
    congr 1
    simp only [w, List.map_cons, List.sum_cons, LinearMap.add_apply,
      LieModule.Weight.toLinear_apply]
    abel
  let S : Submodule ℂ K :=
    { carrier := {x | A ≤ A.comap (T.action x)}
      zero_mem' := by
        intro y _
        change T.action 0 y ∈ A
        rw [map_zero, LinearMap.zero_apply]
        exact A.zero_mem
      add_mem' := by
        intro x y hx hy z hz
        change (T.action (x + y)) z ∈ A
        rw [map_add, LinearMap.add_apply]
        exact A.add_mem (hx hz) (hy hz)
      smul_mem' := by
        intro a x hx y hy
        change (T.action (a • x)) y ∈ A
        rw [map_smul, LinearMap.smul_apply]
        exact A.smul_mem a (hx hy) }
  have hn : (N).toSubmodule ≤ S := by
    change (⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a (-D.positiveElement)).re),
      rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    by_cases hb : rootSpace D.h (a : D.h → ℂ) = ⊥
    · rw [hb] at hx
      have hx₀ : x = 0 := (LieSubmodule.mem_bot x).mp hx
      exact hx₀.symm ▸ S.zero_mem
    · have hane : a ≠ 0 := fun h ↦ (by simpa [h] using ha : False)
      let z : LieModule.Weight ℂ D.h K := ⟨a, hb⟩
      have hzn : z.IsNonZero := fun hz ↦ hane (DFunLike.coe_injective hz)
      let α : D.h.root := ⟨z, by simpa [LieSubalgebra.root] using hzn⟩
      let j : Neg := ⟨α, by
        change (a D.positiveElement).re < 0
        simpa only [map_neg, Complex.neg_re, neg_pos] using ha⟩
      change A ≤ A.comap (T.action x)
      have hx₀ : x ∈ rootSpace D.h (j.val.1 : D.h → ℂ) := hx
      exact iSup_le fun l y hy ↦ Submodule.mem_iSup_of_mem (j :: l) (hneg j x hx₀ l y hy)
  let S₀ : LieSubmodule ℂ (N) T.V :=
    { A with lie_mem := fun {x y} hy ↦ hn x.property hy }
  have hv₀ : v ∈ D₀ [] := by
    apply (Submodule.mem_iInf _).mpr
    intro H
    apply Module.End.mem_eigenspace_iff.mpr
    simpa [w] using hcart H
  have hle : LieSubmodule.lieSpan ℂ (N) {v} ≤ S₀ :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_iSup_of_mem [] hv₀))
  have htop : (LieSubmodule.lieSpan ℂ (N) {v} : LieSubmodule ℂ (N) T.V) = ⊤ :=
    LieSubmodule.toSubmodule_injective (lieSpan_eq_top_of_complementary_eigenvector (N) (B₀)
      (negative_sup_nonnegative_rootSubalgebra_eq_top D.h D.positiveElement) v hv hB)
  rw [htop] at hle
  let B : Set T.V := {y | ∃ l : List Neg, y ∈ D₀ l}
  have hspan : ⊤ ≤ Submodule.span ℂ B := by
    have hAB : A ≤ Submodule.span ℂ B :=
      iSup_le fun l y hy ↦ Submodule.subset_span ⟨l, hy⟩
    exact le_trans (fun _ _ ↦ hle (LieSubmodule.mem_top _)) hAB
  let I := ↥((linearIndepOn_empty ℂ (id : T.V → T.V)).extend (Set.empty_subset B))
  let b : Module.Basis I ℂ T.V := Module.Basis.ofSpan hspan
  have hb (i : I) : b i ∈ B := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  choose l hl using hb
  exact ⟨I, b, l, fun i H ↦ Module.End.mem_eigenspace_iff.mp
    ((Submodule.mem_iInf _).mp (hl i) H)⟩

end ClassicalFPP.BottomLayerCartan
