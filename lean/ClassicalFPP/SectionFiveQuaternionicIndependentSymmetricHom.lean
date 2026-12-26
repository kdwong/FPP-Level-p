import ClassicalFPP.SectionFiveQuaternionicIndependentPrimitive
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorIrreducible

/-! A nonzero normalized map from the original compact type to the literal tensor coefficient. -/

noncomputable section
open LieAlgebra LieModule ClassicalFPP.RationalComodule
open scoped DirectSum TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- An original compact type of highest weight lambda has a nonzero
intertwiner for the independent long-root factors onto the literal
external tensor of symmetric powers, normalized on a highest vector. -/
theorem originalCompactType_independentLines_symmetric_hom
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (lam : Fin (n + 1) → ℕ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (lam i : ℂ)))) :
    let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
    letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
    let d := quaternionicIndependentCompactLieAction (n + 1) η
    let e := quaternionicSymmetricTensorLieAction lam
    letI : LieRingModule (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieModule.compLieHom _ d
    letI : LieRingModule (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) W :=
      LieRingModule.compLieHom _ e
    letI : LieModule ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) W :=
      LieModule.compLieHom _ e
    ∃ u : Fin η.dim → ℂ, u ≠ 0 ∧
      ∃ f : (Fin η.dim → ℂ) →ₗ⁅ℂ, (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)⁆ W,
        f ≠ 0 ∧ f u = quaternionicResidualCoefficientHighest lam := by
  let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let G := ⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let d := quaternionicIndependentCompactLieAction (n + 1) η
  let e := quaternionicSymmetricTensorLieAction lam
  letI : LieRingModule G (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ G (Fin η.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieRingModule G W := LieRingModule.compLieHom _ e
  letI : LieModule ℂ G W := LieModule.compLieHom _ e
  have hηZ : OriginalCompactTypeHighest n η
      (minusculeRowWeight (fun i ↦ ((lam i : ℤ) : ℂ))) := by
    simpa only [Int.cast_natCast] using hη
  obtain ⟨u, hu, hH, hE, hS⟩ :=
    originalCompactType_independentLines_primitive_constituent n η (fun i ↦ (lam i : ℤ)) hηZ
  let S := LieSubmodule.lieSpan ℂ G {u}
  let uS : S := ⟨u, LieSubmodule.subset_lieSpan (Set.mem_singleton u)⟩
  letI : LieModule.IsIrreducible ℂ G S := hS
  letI : LieModule.IsIrreducible ℂ G W := quaternionicSymmetricTensor_lieIrreducible lam
  have huS : uS ≠ 0 := fun hz ↦ hu (congrArg Subtype.val hz)
  obtain ⟨F, hF⟩ := exists_finite_sl2_equiv_of_same_highest
    (fun i ↦ (lam i : ℂ)) uS (quaternionicResidualCoefficientHighest lam) huS
    (quaternionicSymmetricTensor_primitive lam).1
    (fun i ↦ by
      apply Subtype.ext
      change ⁅finiteSl2Generator i 2, u⁆ = (lam i : ℂ) • u
      simpa only [Int.cast_natCast] using hH i)
    (quaternionicSymmetricTensor_primitive lam).2.1
    (fun i ↦ by
      apply Subtype.ext
      change ⁅finiteSl2Generator i 0, u⁆ = 0
      exact hE i) (quaternionicSymmetricTensor_primitive lam).2.2
  have hc : TauCeti.HasInvariantOutsideIrreducible ℂ G :=
    hasInvariantOutsideIrreducible_finiteDirectSum
      (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (fun _ ↦ TauCeti.hasInvariantOutsideIrreducible_of_toLieSubalgebra_eq_top
        (t := TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))
        (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
          (zero_ne_one : (0 : Fin 2) ≠ 1)))
  obtain ⟨p, hpS, hpId, hpLie⟩ := hc.exists_equivariant_projection S
  let q : (Fin η.dim → ℂ) →ₗ⁅ℂ,G⁆ S :=
    { p.codRestrict S.toSubmodule hpS with
      map_lie' := fun {X v} ↦ Subtype.ext (hpLie X v) }
  let f := F.toLieModuleHom.comp q
  have hfu : f u = quaternionicResidualCoefficientHighest lam := by
    change F (q u) = _
    rw [show q u = uS from Subtype.ext (hpId u uS.property)]
    exact hF
  refine ⟨u, hu, f, ?_, hfu⟩
  intro hz
  apply (quaternionicSymmetricTensor_primitive lam).1
  exact hfu.symm.trans (by rw [hz]; rfl)

end ClassicalFPP.SectionFive
