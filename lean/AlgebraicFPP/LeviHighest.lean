import ClassicalFPP.CompactLeviHighestWeightExistence
import ClassicalFPP.CompactHighestGrading

/-! Existence and uniqueness of the exterior highest weight.
Existence only uses a finite-dimensional representation of the
compact Levi Lie algebra. Uniqueness for a rational simple type
follows from maximality on the open dominant chamber. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)


set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 3000

/-- A finite-dimensional representation, in particular the pullback
of an exterior factor by a homomorphism of tangent Lie algebras,
admits a highest vector for the compact Levi roots. -/
theorem exists_highest_of_differential {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ ξ : C.Weight, ∃ v : V, v ≠ 0 ∧ (∀ T, ρ (C.tangent T) v = ξ T • v) ∧
      ∀ Y, Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl → ρ Y v = 0 := by
  let L := Q.l.comap P.k.incl
  let e := C.compactLeviLieEquiv
  let j : D.h →ₗ⁅ℂ⁆ L := C.compactCartanInLeviAlgebra.incl.comp
    C.compactCartanInLeviEquiv.toLieHom
  let d := ρ.comp e.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom _ d
  let : LieModule ℂ L V := LieModule.compLieHom _ d
  let : LieRingModule D.h V := LieRingModule.compLieHom _ (d.comp j)
  let : LieModule ℂ D.h V := LieModule.compLieHom _ (d.comp j)
  let H := j D.positiveElement
  obtain ⟨z, hz, hmax⟩ := exists_maximal_real_eigenspace (d H)
  have hcomm (T : D.h) : ⁅H, j T⁆ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change ⁅(((D.positiveElement : P.k) : ℂ ⊗[ℝ] g₀)),
      (((T : P.k) : ℂ ⊗[ℝ] g₀))⁆ = 0
    rw [← C.include_eq D.positiveElement, ← C.include_eq T]
    exact congrArg Subtype.val
      (trivial_lie_zero Q.C.h Q.C.h (C.includeCompact D.positiveElement) (C.includeCompact T))
  let E : LieSubmodule ℂ D.h V :=
    { (d H).eigenspace z with
      lie_mem := fun {T v} hv ↦ by
        apply Module.End.mem_eigenspace_iff.mpr
        have he : ⁅H, v⁆ = z • v := Module.End.mem_eigenspace_iff.mp hv
        change ⁅H, ⁅j T, v⁆⁆ = z • ⁅j T, v⁆
        rw [leibniz_lie, hcomm, zero_lie, zero_add, he, lie_smul] }
  let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  let : Nonempty (LieModule.Weight ℂ D.h E) := by
    by_contra! h
    simpa only [iSup_of_empty, bot_ne_top] using LieModule.iSup_genWeightSpace_eq_top' ℂ D.h E
  let ν₀ : LieModule.Weight ℂ D.h E := Classical.choice inferInstance
  obtain ⟨v, hv, hν⟩ := LieModule.exists_forall_lie_eq_smul ℂ D.h E ν₀
  let w : V := v.val
  have hw : w ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hHw : ⁅H, w⁆ = z • w := Module.End.mem_eigenspace_iff.mp v.property
  let S : Submodule ℂ L := (LieModule.toEnd ℂ L V).flip w |>.ker
  have hS : ((positiveRootSubalgebra D.h D.positiveElement).comap (L).incl).toSubmodule ≤ S := by
    refine C.compactLeviPositive_le_eigenspaces.trans (iSup₂_le fun a ha x hx ↦ ?_)
    change ⁅x, w⁆ = 0
    have hHx : ⁅H, x⁆ = a • x := Module.End.mem_eigenspace_iff.mp hx
    have hh : ⁅H, ⁅x, w⁆⁆ = (a + z) • ⁅x, w⁆ := by
      rw [leibniz_lie, hHx, hHw, smul_lie, lie_smul, add_smul]
    have he : ⁅x, w⁆ ∈ (d H).eigenspace (a + z) := Module.End.mem_eigenspace_iff.mpr hh
    have hlt : z.re < (a + z).re := by
      rw [Complex.add_re]
      exact lt_add_of_pos_left _ ha
    rw [hmax (a + z) hlt, Submodule.mem_bot] at he
    exact he
  refine ⟨ν₀.toLinear, w, hw, ?_, ?_⟩
  · intro T
    have hT : e.symm (j T) = C.tangent T :=
      e.injective ((e.apply_symm_apply _).trans (C.compactLeviLieEquiv_tangent T).symm)
    have he : ρ (e.symm (j T)) w = ν₀ T • w :=
      congrArg (fun z : E ↦ z.val) (hν T)
    rwa [hT] at he
  · intro x hx
    have hm : e x ∈ (positiveRootSubalgebra D.h D.positiveElement).comap (L).incl := by
      obtain ⟨y, hy, hey⟩ := hx
      have hea : Function.Injective P.k.incl := Subtype.val_injective
      have he : (e x : P.k) = y :=
        hea ((C.compactLeviLieEquiv_ambient x).trans hey.symm)
      change (e x : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement
      rwa [he]
    have hh : ⁅e x, w⁆ = 0 := hS hm
    change ρ (e.symm (e x)) w = 0 at hh
    rwa [e.symm_apply_apply] at hh


variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

private theorem highest_re_le (τ : LeviCompactType B) {μ ν : C.Weight}
    (hμ : C.IsLeviHighestWeight τ μ) (hν : C.IsLeviHighestWeight τ ν)
    (T : D.h) (ht : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0) :
    (μ T).re ≤ (ν T).re := by
  let := τ.action
  obtain ⟨x,hx,he,_⟩ := hμ
  by_contra! h
  have hz := (C.leviCompactType_weightEvaluation_of_highestWeight τ ν hν T ht).2 (μ T) h
  have hm := Module.End.mem_eigenspace_iff.mpr (he T)
  rw [hz,Submodule.mem_bot] at hm
  exact hx hm

/-- Uniqueness in the Cartan of the original compact group. -/
theorem leviHighestWeight_unique (τ : LeviCompactType B) {μ ν : C.Weight}
    (hμ : C.IsLeviHighestWeight τ μ) (hν : C.IsLeviHighestWeight τ ν) : μ = ν := by
  let H := D.positiveElement
  have he (T : D.h) (ht : ∀ α : D.h.root, (α.1 H).re < 0 → (α.1 T).re ≤ 0) :
      (μ T).re = (ν T).re :=
    le_antisymm (C.highest_re_le τ hμ hν T ht) (C.highest_re_le τ hν hμ T ht)
  have hH := he H (fun _ h ↦ h.le)
  have hx (T : D.h) : (μ T).re = (ν T).re := by
    let f := fun α : D.h.root ↦ (α.1 T).re / -(α.1 H).re
    obtain ⟨r,hr⟩ := (Set.finite_range f).bddAbove
    have hy : ∀ α : D.h.root, (α.1 H).re < 0 → (α.1 (T + r • H)).re ≤ 0 := by
      intro α ha
      have h : (α.1 T).re ≤ r * -(α.1 H).re :=
        (div_le_iff₀ (neg_pos.mpr ha)).mp (hr (Set.mem_range_self α))
      change ((α.1.toLinear : C.Weight) (T + r • H)).re ≤ 0
      rw [map_add,LinearMap.map_smul_of_tower,Complex.add_re,Complex.smul_re,smul_eq_mul]
      change (α.1 T).re + r * (α.1 H).re ≤ 0
      linarith
    have h := he _ hy
    simp only [map_add,LinearMap.map_smul_of_tower,Complex.add_re,Complex.smul_re,smul_eq_mul,hH] at h
    exact add_right_cancel h
  apply LinearMap.ext
  intro T
  apply Complex.ext
  · exact hx T
  have h := hx (Complex.I • T)
  simpa using h

end ClassicalFPP.BottomLayerCartan
