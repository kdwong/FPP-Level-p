import ClassicalFPP.SectionFourLemma47StandardModule

/-! Multiplicity for the zero-rank enlarged datum. -/

noncomputable section

open CategoryTheory Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra 0

private theorem rankZeroCompact_scalars : Function.Surjective (algebraMap ℂ A) := by
  intro a
  refine ⟨Bialgebra.counitAlgHom ℂ A a, ?_⟩
  apply compactCoordinateAlgebraicPointsSeparate 0
  intro p
  have hp : p = Bialgebra.counitAlgHom ℂ A := by
    apply compactComplexCoordinate_ext 0
    ext i
    exact isEmptyElim i
  rw [p.commutes, hp, Algebra.algebraMap_self, RingHom.id_apply]

private theorem point_separation_of_scalars {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (h : Function.Surjective (algebraMap ℂ B)) : AlgebraicPointsSeparate B := by
  intro v w e
  obtain ⟨v₀, rfl⟩ := h v
  obtain ⟨w₀, rfl⟩ := h w
  have he := e (Bialgebra.counitAlgHom ℂ B)
  simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at he
  rw [he]

private def comoduleHomEquiv_of_scalars {B V W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [c : TauCeti.Comodule ℂ B V] [d : TauCeti.Comodule ℂ B W]
    (h : Function.Surjective (algebraMap ℂ B)) :
    TauCeti.Comodule.Hom ℂ B V W ≃ₗ[ℂ] (V →ₗ[ℂ] W) := by
  refine LinearEquiv.ofBijective
    { toFun := TauCeti.Comodule.Hom.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨TauCeti.Comodule.Hom.toLinearMap_injective, ?_⟩
  intro f
  refine ⟨⟨f, colinear_of_algebraicPoints (point_separation_of_scalars h) f ?_⟩, rfl⟩
  intro p v
  have hp : p = (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv := by
    apply AlgHom.ext
    intro b
    obtain ⟨z, rfl⟩ := h b
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [hp, atPoint_convOne, atPoint_convOne]

local notation "J₀" => Lemma47SplitBlock 0 0 0
local notation "I₀" => @lemma47SplitBlockAxes 0 0 0
local notation "K₀" => originalSymplecticCartanPair 0

private local instance : LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 0) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp

/-- In the zero-rank case the original compact type is the trivial line,
and it has multiplicity one in the normalized induction. -/
theorem lemma47SplitStandardModule_zero_finrank
    (e : Fin 0 ⊕ Sigma I₀ ≃ Fin 0) (d : J₀ → ℝ) (hd : ∀ x, 0 < d x) (he : Function.Injective d)
    (t : J₀ → ℂ) (c : TauCeti.Comodule ℂ A ℂ) :
    let S := lemma47SplitStandardModule e d hd he 1 (isEmptyElim : Fin 0 → ℕ)
      (fun i ↦ isEmptyElim i) (Representations.trivialCoefficients (K₀).pairCoordinates (ModuleCat.of ℂ ℂ)) t
    letI := c
    letI := S.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A ℂ S.V) = 1 := by
  let w := lemma47SplitAxis I₀ e d
  let B := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
  let f := lemma47SplitCompactComplexRestriction w
  let Z := lemma47SplitInducingCoefficient e d hd he 1 (isEmptyElim : Fin 0 → ℕ)
    (fun i ↦ isEmptyElim i) (Representations.trivialCoefficients (K₀).pairCoordinates (ModuleCat.of ℂ ℂ))
  have hb : Function.Surjective (algebraMap ℂ B) := by
    intro b
    obtain ⟨a, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective w b
    obtain ⟨x, rfl⟩ := rankZeroCompact_scalars a
    exact ⟨x, (f.toAlgHom.commutes x).symm⟩
  dsimp only
  rw [lemma47SplitStandardModule_finrank e d hd he 1 (isEmptyElim : Fin 0 → ℕ)
    (fun i ↦ isEmptyElim i) (Representations.trivialCoefficients (K₀).pairCoordinates (ModuleCat.of ℂ ℂ)) t c]
  let _ : TauCeti.Comodule ℂ B ℂ := by
    let _ := c
    exact Corestrict f.toCoalgHom
  let _ := Z.coaction
  exact (comoduleHomEquiv_of_scalars (V := ℂ) (W := Z.V) hb).finrank_eq.trans
    (show Module.finrank ℂ (ℂ →ₗ[ℂ] ℂ) = 1 from by simp)

end ClassicalFPP.SectionFour
