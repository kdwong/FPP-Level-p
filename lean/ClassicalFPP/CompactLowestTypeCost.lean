import ClassicalFPP.HighestLineOfSimple
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.RationalCompactGKModule

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem eigenvalue_eq_or_re_lt_of_negative_generation
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {I : Type*} (α : I → ℂ) (hα : ∀ i, 0 < (α i).re)
    (hn : n.toSubmodule ≤ ⨆ i, (LieModule.toEnd ℂ L L H).eigenspace (-α i))
    (z : ℂ) (v : V) (hv : v ≠ 0) (hz : ⁅H, v⁆ = z • v)
    (hb : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v)
    (t : ℂ) (w : V) (hw : w ≠ 0) (ht : ⁅H, w⁆ = t • w) : t = z ∨ t.re < z.re := by
  let T := LieModule.toEnd ℂ L V H
  let S := {a : ℂ | a = z ∨ a.re < z.re}
  let U := ⨆ a ∈ S, T.eigenspace a
  have hU (a : ℂ) (ha : a ∈ S) : T.eigenspace a ≤ U :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  let A : Submodule ℂ L :=
    { carrier := {Y | U ≤ U.comap (LieModule.toEnd ℂ L V Y)}
      zero_mem' := by intro x _; simpa only [Submodule.mem_comap, toEnd_apply_apply,
        zero_lie] using U.zero_mem
      add_mem' := by
        intro Y Z hY hZ x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, add_lie]
        exact U.add_mem (hY hx) (hZ hx)
      smul_mem' := by
        intro c Y hY x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, smul_lie]
        exact U.smul_mem c (hY hx) }
  have hN : n.toSubmodule ≤ A := hn.trans (iSup_le fun i Y hY ↦ by
    change U ≤ U.comap (LieModule.toEnd ℂ L V Y)
    refine iSup₂_le fun a ha x hx ↦ ?_
    have hY' : ⁅H, Y⁆ = (-α i) • Y := Module.End.mem_eigenspace_iff.mp hY
    have hx' : ⁅H, x⁆ = a • x := Module.End.mem_eigenspace_iff.mp hx
    have ha' : a.re ≤ z.re := by
      rcases ha with h | h
      · exact (congrArg Complex.re h).le
      · exact h.le
    apply hU (a - α i) (Or.inr (by rw [Complex.sub_re]; linarith [hα i]))
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅Y, x⁆⁆ = (a - α i) • ⁅Y, x⁆
    rw [leibniz_lie, hY', hx', smul_lie, lie_smul]
    module)
  let U' : LieSubmodule ℂ n V :=
    { U with lie_mem := fun {Y _} hx ↦ hN Y.property hx }
  have hle : (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule ≤ U :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (show v ∈ U' from hU z (Or.inl rfl) (Module.End.mem_eigenspace_iff.mpr hz)))
  rw [lieSpan_eq_top_of_complementary_eigenvector n b hspan v hv hb] at hle
  by_contra hnot
  have hd : Disjoint (T.eigenspace t) U :=
    T.eigenspaces_iSupIndep.disjoint_biSup (show t ∉ S from hnot)
  exact hw (Submodule.disjoint_def.mp hd w
    (Module.End.mem_eigenspace_iff.mpr ht) (hle Submodule.mem_top))

namespace BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

set_option maxHeartbeats 1200000 in
/-- The prescribed positive compact roots determine a unique highest weight
of each irreducible original compact type. -/
theorem compactType_highestWeight_eq (δ : CompactType A₀) (μ ν : C.Weight)
    (hμ : D.IsHighestWeight δ μ) (hν : D.IsHighestWeight δ ν) : μ = ν := by
  let T := P.compactTypeGKModule C.ambientPoints δ
  let d : P.k →ₗ⁅ℂ⁆ Module.End ℂ (Fin δ.dim → ℂ) := T.action
  letI : LieRingModule P.k (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ P.k (Fin δ.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieModule.IsIrreducible ℂ P.k (Fin δ.dim → ℂ) := by
    let _ := δ.action
    let _ : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
    let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
      Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
    refine LieModule.IsIrreducible.mk fun S hS ↦ ?_
    have hs (x : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) (v : Fin δ.dim → ℂ)
        (hv : v ∈ S.toSubmodule) : RationalComodule.lieAction (Fin δ.dim → ℂ) x v ∈ S.toSubmodule :=
      LinearMap.congr_fun (T.differential x) v ▸ S.lie_mem
        (x := (P.compactLiePair C.ambientPoints).inclusion x) hv
    let N := RationalComodule.lieStableSubcomoduleOfConnected C.ambientPoints C.ambientConnected
      S.toSubmodule hs
    have hN : N.toSubmodule = S.toSubmodule :=
      RationalComodule.lieStableSubcomoduleOfConnected_toSubmodule _ _ _ _
    rcases δ.simple.2 N with hbot | htop
    · have he := hN.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hbot)
      exact (hS (LieSubmodule.toSubmodule_injective he)).elim
    · exact LieSubmodule.toSubmodule_injective
        (hN.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_top.mpr htop))
  obtain ⟨v, hv, hvH, hvN⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ μ).mp hμ
  obtain ⟨w, hw, hwH, hwN⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ ν).mp hν
  let H := D.positiveElement
  let n := positiveRootSubalgebra D.h (-H)
  let b := nonnegativeRootSubalgebra D.h H
  let α : {a : ℂ // 0 < a.re} → ℂ := Subtype.val
  have hα (i : {a : ℂ // 0 < a.re}) : 0 < (α i).re := i.property
  have hn : n.toSubmodule ≤
      ⨆ i : {a : ℂ // 0 < a.re}, (LieModule.toEnd ℂ P.k P.k (H : P.k)).eigenspace (-α i) := by
    change (positiveRootSubalgebra D.h (-H)).toSubmodule ≤ _
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    let i : {a : ℂ // 0 < a.re} := ⟨-a H, by simpa only [map_neg] using ha⟩
    apply Submodule.mem_iSup_of_mem i
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : P.k), x⁆ = -(-a H) • x
    rw [neg_neg]
    exact C.compactRootSpace_lie_eq_smul a hx H
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb {z : Fin δ.dim → ℂ} {η : C.Weight}
      (hz : ∀ U : D.h, d (U : P.k) z = η U • z)
      (hzN : ∀ U : positiveRootSubalgebra D.h H, d (U : P.k) z = 0)
      (Y : P.k) (hY : Y ∈ b) : ∃ c : ℂ, ⁅Y, z⁆ = c • z := by
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h H hreg
    have hY' : Y ∈ b.toSubmodule := hY
    obtain ⟨X, hX, Z, hZ, hXZ⟩ := Submodule.mem_sup.mp (hs ▸ hY')
    refine ⟨η ⟨X, hX⟩, ?_⟩
    change d Y z = _
    rw [← hXZ, map_add, LinearMap.add_apply, hzN ⟨Z, hZ⟩, add_zero]
    exact hz ⟨X, hX⟩
  have hspan := negative_sup_nonnegative_rootSubalgebra_eq_top D.h H
  have hve : ⁅(H : P.k), v⁆ = μ H • v := hvH H
  have hwe : ⁅(H : P.k), w⁆ = ν H • w := hwH H
  have he₁ := eigenvalue_eq_or_re_lt_of_negative_generation n b hspan (H : P.k)
    α hα hn (μ H) v hv hve (hb hvH hvN) (ν H) w hw hwe
  have he₂ := eigenvalue_eq_or_re_lt_of_negative_generation n b hspan (H : P.k)
    α hα hn (ν H) w hw hwe (hb hwH hwN) (μ H) v hv hve
  have he : ν H = μ H := by
    rcases he₁ with he | hlt
    · exact he
    · rcases he₂ with he | hlt'
      · exact he.symm
      · exact (hlt.asymm hlt').elim
  have hline := eigenspace_eq_span_of_simple n b hspan (H : P.k)
    α hα hn (μ H) v hv hve (hb hvH hvN)
  have hwm : w ∈ (LieModule.toEnd ℂ P.k (Fin δ.dim → ℂ) (H : P.k)).eigenspace (μ H) :=
    Module.End.mem_eigenspace_iff.mpr (he ▸ hwe)
  rw [hline] at hwm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwm
  apply LinearMap.ext
  intro U
  have hUw : d (U : P.k) w = μ U • w := by
    have hvU : d (U : P.k) v = μ U • v := hvH U
    rw [← hc, map_smul, hvU, smul_comm]
  exact (smul_left_injective ℂ hw) (hUw.symm.trans (hwH U))

/-- The lowest-type norm bound applies to the specified highest weight
of that type. -/
theorem compactType_cost_le_of_isLowest
    {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : RationalRepresentation A₀ V}
    {δ σ : CompactType A₀} {μ γ : C.Weight}
    (hlow : D.IsLowest ρ δ) (hμ : D.IsHighestWeight δ μ)
    (hσ : σ.Occurs ρ) (hγ : D.IsHighestWeight σ γ) : D.cost μ ≤ D.cost γ := by
  obtain ⟨_, μ₀, hμ₀, hmin⟩ := hlow
  rw [← C.compactType_highestWeight_eq δ μ₀ μ hμ₀ hμ]
  exact hmin σ γ hσ hγ

end BottomLayerCartan

end ClassicalFPP
