import ClassicalFPP.InflatedFirstLevel

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

private theorem finiteMultiplicities_corestrict {A B U : Type*}
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [AddCommGroup U] [Module ℂ U]
    (φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
    (c : RationalRepresentation A U) (hc : HasFiniteMultiplicities c) :
    HasFiniteMultiplicities (corestrictRationalComodule φ c) := by
  classical
  let _ := c
  let _ := corestrictRationalComodule φ c
  intro n d hs
  let _ := d
  let σ : CompactType B := ⟨n, d, hs⟩
  by_cases ho : σ.Occurs (corestrictRationalComodule φ c)
  · obtain ⟨τ, _, hτ⟩ := compactType_descends_of_occurs_corestrict φ hφ c σ ho
    have hm : letI := σ.action
        Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] B) (Fin σ.dim → ℂ) U) := by
      rw [← hτ]
      let _ := τ.action
      let _ := corestrictRationalComodule φ τ.action
      let : Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) U) :=
        hc τ.dim τ.action τ.simple
      exact Module.Finite.equiv (corestrictHomEquiv_of_injective φ hφ τ.action c)
    exact hm
  · apply Module.Finite.of_surjective
      (0 : ℂ →ₗ[ℂ] Hom ℂ (ℂ ⊗[ℝ] B) (Fin n → ℂ) U)
    intro f
    refine ⟨0, Hom.toLinearMap_injective ?_⟩
    have hf : f.toLinearMap = 0 := by
      by_contra hf
      exact ho ⟨f, hf⟩
    exact hf.symm

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g}
  (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp φ.toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))
  {U : Type*} [AddCommGroup U] [Module ℂ U]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inflation of the original Harish--Chandra module, retaining its Lie action. -/
def inflatedHarishChandraAction (X : HarishChandraAction P U) : HarishChandraAction (inflatedCartanPair P φ e he) U where
  compactAction := corestrictRationalComodule φ.toCoalgHom X.compactAction
  lieAction := X.lieAction
  harishChandra := by
    refine (PairCoordinates.harishChandra_iff _ _ _).mpr
      ⟨(PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · let _ := X.compactAction
      let _ := corestrictRationalComodule φ.toCoalgHom X.compactAction
      intro T
      apply LinearMap.ext
      intro v
      have h := corestrict_coactComponent φ.toCoalgHom X.compactAction
        (tangentFunctional (ℂ ⊗[ℝ] B) T) v
      rw [he T] at h
      exact (LinearMap.congr_fun (X.agreesOnLieK (e T)) v).trans h.symm
    · let _ := P.adjoint
      let _ := X.compactAction
      let _ := tensor ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g) U
      obtain ⟨F, hF⟩ := X.adjointCompatible
      let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
      let _ := corestrictRationalComodule φ.toCoalgHom X.compactAction
      let _ := tensor ℂ (ℂ ⊗[ℝ] B) (ℂ ⊗[ℝ] g) U
      exact ⟨corestrictTensorHom φ P.adjoint X.compactAction X.compactAction F, hF⟩
    · exact finiteMultiplicities_corestrict φ.toCoalgHom hφ X.compactAction X.admissible
    · exact X.finitelyGenerated

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inflation preserves and reflects irreducibility of Harish--Chandra modules. -/
theorem inflatedHarishChandraAction_irreducible_iff (X : HarishChandraAction P U) :
    (inflatedHarishChandraAction φ hφ e he X).IsIrreducible ↔ X.IsIrreducible := by
  let _ := X.compactAction
  let _ := corestrictRationalComodule φ.toCoalgHom X.compactAction
  let E := corestrictSubcomoduleOrderIso φ.toCoalgHom hφ X.compactAction
  constructor
  · rintro ⟨hU, hX⟩
    refine ⟨hU, fun S hS => ?_⟩
    rcases hX (E S) hS with h | h
    · exact Or.inl (E.injective (h.trans E.map_bot.symm))
    · exact Or.inr (E.injective (h.trans E.map_top.symm))
  · rintro ⟨hU, hX⟩
    refine ⟨hU, fun S hS => ?_⟩
    rcases hX (E.symm S) hS with h | h
    · exact Or.inl (by simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h)
    · exact Or.inr (by simpa only [E.apply_symm_apply, E.map_top] using congrArg E h)

/-- The first noncompact level of the original Harish--Chandra module is unchanged. -/
theorem firstNoncompactLevel_inflatedHarishChandraAction (X : HarishChandraAction P U) (D : CompactWeightData P) :
    (inflatedHarishChandraAction φ hφ e he X).firstNoncompactLevel
      (inflatedCompactWeightData φ hφ e he D) = X.firstNoncompactLevel D :=
  rationalFirstNoncompactLevel_corestrict_eq φ hφ e he D X.compactAction

end ClassicalFPP
