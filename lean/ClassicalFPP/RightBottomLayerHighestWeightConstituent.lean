import ClassicalFPP.RightBottomLayerHighestWeightEmbedding
import ClassicalFPP.PairIrreducibleSubquotientOfVector
import ClassicalFPP.SectionThreeRealization

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (Representations.{0} Q.ambientPair)]
  [pQ : EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

variable {d : CompactWeightData P}
  (C : BottomLayerCartan d Q)

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pQ pL in
/-- An occurring Levi type and an ambient compact type with the
correspondingly shifted highest weight give an irreducible subquotient of
right cohomological induction containing that ambient type. -/
theorem exists_rightCohomologicalInduction_subquotient_of_shifted_highestWeight
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hZ : bZ.toForm.Nondegenerate)
    (δ : CompactType A₀) (τ : LeviCompactType B) (μ ξ : C.Weight)
    (hδ : d.IsHighestWeight δ μ) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (hocc : τ.Occurs Z.coaction)
    (p : (P.compactTypeGKModule hC δ).InvariantHermitianForm
      (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : (P.compactTypeGKModule hC δ).V, v ≠ 0 → 0 < (p.toForm v v).re) :
    ∃ Y : Representations.{0} P.pairCoordinates, Y.IsIrreducible ∧
      Representations.IsSubquotient Y (X) ∧ δ.Occurs Y.coaction := by
  obtain ⟨j, hj, _⟩ := Q.exists_rightBottomLayer_highestWeight_embedding
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ C φ hZ δ τ μ ξ hδ hτ hshift p hp
  let _ := τ.action
  let _ := Z.coaction
  obtain ⟨f, hf⟩ := hocc
  obtain ⟨t, ht⟩ : ∃ t : Fin τ.dim → ℂ, f t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hm : f t ∈ τ.isotypic Z.coaction := by
    apply le_iSup (fun F : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) Z.V ↦
      LinearMap.range F.toLinearMap) f
    exact ⟨t, rfl⟩
  let v : τ.isotypic Z.coaction := ⟨f t, hm⟩
  have hv : (j v : (X).V) ≠ 0 := by
    intro h
    have e : j v = j 0 := (Subtype.ext h).trans j.map_zero.symm
    exact ht (congrArg Subtype.val (hj e))
  have hδocc : δ.Occurs (X).coaction := by
    by_contra hnil
    have hbot := δ.isotypic_eq_bot_of_absent (X).coaction hnil
    exact hv ((Submodule.mem_bot ℂ).mp (hbot ▸ (j v).property))
  let _ := δ.action
  let _ := (X).coaction
  obtain ⟨F, hF⟩ := hδocc
  obtain ⟨Y, N, i, q, hY, hi, hq, g, _, hg⟩ :=
    (X).exists_irreducible_subquotient_preserving_compact_type hC δ.action δ.simple.2 F hF
  let _ := N.coaction
  let _ := Y.coaction
  let fY := (toComoduleHom (morphism_intertwines q)).comp g
  have hYocc : δ.Occurs Y.coaction := by
    refine ⟨fY, fun h ↦ ?_⟩
    let _ : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
    obtain ⟨w, hw⟩ := exists_ne (0 : Fin δ.dim → ℂ)
    have he := LinearMap.congr_fun h w
    exact hw (hg (he.trans (map_zero ((linearMap q).comp g.toLinearMap)).symm))
  exact ⟨Y, hY, ⟨N, i, q, hi, hq⟩, hYocc⟩

end ClassicalFPP.ProperThetaStableParabolic
