import ClassicalFPP.RightInductionInducingMultiplicity
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.PairIrreducibleSubquotientOfVector

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "ResK" => ClassicalFPP.GKModule.restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- The multiplicity equality in middle-degree induction holds for the
original compact type and its prescribed shifted Levi type. -/
theorem exists_ambientMultiplicityEquiv_leviMultiplicity_of_grading
    (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (L : GKModule.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hscalar : ∀ x, (Q.normalizedLevi L).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x) :
    letI := δ.action
    letI := τ.action
    letI := L.coaction
    let I := Q.rightCohomologicalInduction Q.degree L
    letI := I.coaction
    Nonempty (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ]
      TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) := by
  let I := Q.rightCohomologicalInduction Q.degree L
  let K := P.compactTypePairLift C.ambientPoints δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ K.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  obtain ⟨E⟩ := C.exists_rightCohomologicalInduction_inducingMultiplicityEquiv_of_grading
    T hT hTfin S hS hSfin i₀ hi₀ j₀ hj₀ L τ ξ hτ hscalar K
    (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos
  let F := GKModule.fullCompactHomEquiv
    (P.compactLiePair_full C.ambientPoints) K ((ResK).obj I)
  letI := δ.action
  letI : TauCeti.Comodule ℂ A (ULift.{u} (Fin δ.dim → ℂ)) := transport δ.action e
  letI := I.coaction
  let G := linearEquivComoduleHomCongr e (LinearEquiv.refl ℂ I.V)
    (transportHom δ.action e).map_coact (by simp)
  exact ⟨G.symm.trans (F.symm.trans E)⟩

/-- The multiplicity equality in middle-degree induction holds for the
original compact type and its prescribed shifted Levi type. -/
theorem exists_ambientMultiplicityEquiv_leviMultiplicity
    (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (L : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hL : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction) :
    letI := δ.action
    letI := τ.action
    letI := L.coaction
    let I := Q.rightCohomologicalInduction Q.degree L
    letI := I.coaction
    Nonempty (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ]
      TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) :=
  C.exists_ambientMultiplicityEquiv_leviMultiplicity_of_grading
    T hT hTfin S hS hSfin i₀ hi₀ j₀ hj₀ L δ τ ξ hδ hτ
    (C.normalizedLevi_grading_of_occurring_highestWeight L lam hL τ ξ hτ hocc)

/-- In the actual right induction the shifted compact type has the same
multiplicity as the given compact Levi type. -/
theorem ambientMultiplicity_eq_leviMultiplicity
    (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (L : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hL : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction) :
    letI := δ.action
    letI := τ.action
    letI := L.coaction
    let I := Q.rightCohomologicalInduction Q.degree L
    letI := I.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) I.V) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) :=
  (Classical.choice (C.exists_ambientMultiplicityEquiv_leviMultiplicity
    T hT hTfin S hS hSfin i₀ hi₀ j₀ hj₀ L lam hL δ τ ξ hδ hτ hocc)).finrank_eq

/-- The actual right induction has an irreducible subquotient in which
the prescribed shifted compact type survives. This construction needs
no choice of a Hermitian form on the inducing module. -/
theorem exists_prescribedAmbientSubquotient
    (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (L : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hL : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction) :
    ∃ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible ∧
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree L) ∧
      δ.Occurs Y.coaction := by
  let I := Q.rightCohomologicalInduction Q.degree L
  letI := δ.action
  letI := τ.action
  letI := L.coaction
  letI := I.coaction
  obtain ⟨E⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity
    T hT hTfin S hS hSfin i₀ hi₀ j₀ hj₀ L lam hL δ τ ξ hδ hτ hocc
  obtain ⟨f, hf⟩ := hocc
  let g := E.symm f
  have hg : g.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    have hz' : g = 0 := TauCeti.Comodule.Hom.ext fun v ↦ LinearMap.congr_fun hz v
    have he := congrArg E hz'
    simpa only [g, LinearEquiv.apply_symm_apply, map_zero, TauCeti.Comodule.Hom.zero_toLinearMap] using
      congrArg TauCeti.Comodule.Hom.toLinearMap he
  obtain ⟨Y, N, i, q, hY, hi, hq, j, _, hj⟩ :=
    I.exists_irreducible_subquotient_preserving_compact_type C.ambientPoints δ.action δ.simple.2 g hg
  letI := N.coaction
  letI := Y.coaction
  let s := (GKModule.toComoduleHom (GKModule.morphism_intertwines q)).comp j
  refine ⟨Y, hY, ⟨N, i, q, hi, hq⟩, s, ?_⟩
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨w, hw⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  intro hz
  apply hw
  apply hj
  change s w = s 0
  rw [show s w = 0 from LinearMap.congr_fun hz w, map_zero]

end ClassicalFPP.BottomLayerCartan
