import ClassicalFPP.CompactLeviLieCartan
import ClassicalFPP.CompactGradingSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector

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

/-- Every rational compact Levi type has a highest vector for the
positive compact Levi roots prescribed by the ambient positive system. -/
theorem exists_leviHighestWeight (τ : LeviCompactType B) :
    ∃ ν : C.Weight, C.IsLeviHighestWeight τ ν := by
  let V := Fin τ.dim → ℂ
  letI := τ.action
  letI : Nontrivial V := τ.simple.1
  let L := Q.l.comap P.k.incl
  let e := C.compactLeviLieEquiv
  let j : D.h →ₗ⁅ℂ⁆ L := C.compactCartanInLeviAlgebra.incl.comp
    C.compactCartanInLeviEquiv.toLieHom
  let d := (lieAction (B := B) V).comp e.symm.toLieHom
  letI : LieRingModule L V := LieRingModule.compLieHom _ d
  letI : LieModule ℂ L V := LieModule.compLieHom _ d
  letI : LieRingModule D.h V := LieRingModule.compLieHom _ (d.comp j)
  letI : LieModule ℂ D.h V := LieModule.compLieHom _ (d.comp j)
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
  letI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  letI : Nonempty (LieModule.Weight ℂ D.h E) := by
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
    have he : lieAction (B := B) V (e.symm (j T)) w = ν₀ T • w :=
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
    change lieAction (B := B) V (e.symm (e x)) w = 0 at hh
    rwa [e.symm_apply_apply] at hh

end ClassicalFPP.BottomLayerCartan
