import AlgebraicFPP.UnitaryLeviCharacter
import ClassicalFPP.SectionFourMatrixCharacterReindex

/-! Independence of central characters from the order of the axes of a summand. -/
noncomputable section
open Matrix LieAlgebra CategoryTheory WithConv Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre.Realization
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {w : I → ℝ} {x y : ℝ}
  {L : Type} [LieRing L] [LieAlgebra ℂ L] (D : Realization L w)
  (e : J ≃ {i // w i = x}) (f : K ≃ {i // w i = y})

theorem inclusion_reindex [DecidableEq J] (e' : J ≃ {i // w i = x}) :
    (D.inclusion e').comp (Matrix.reindexLieEquiv (e.trans e'.symm)).toLieHom =
      D.inclusion e := by
  apply LieHom.ext
  intro X
  apply D.inj
  rw [LieHom.comp_apply,D.matrix_inclusion,D.matrix_inclusion]
  apply restrict_injective e' (extend_inside e' _) (extend_inside e _)
  rw [restrict_extend]
  ext i j
  change (Matrix.reindexLieEquiv (e.trans e'.symm) X) i j = _
  simp [Matrix.reindexLieEquiv_apply,Matrix.reindex_apply,restrict,extend,
    (e' i).property,(e' j).property]

end PolarRestriction.Fibre.Realization

namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {u : ℝ}
  {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The labelled central characters hold in every ordering within
a summand, since permutation conjugation fixes its center. -/
theorem character_in_any_axes (h : Q.HasBlockCharacter u ρ)
    (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
    (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1) (k : Fin d.length) :
    let n := (d.block k).topSize + (d.block k).bottomSize
    HasInfinitesimalCharacter (ρ.comp (Q.blockInclusion σ k hs))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (fun i ↦ (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ))) := by
  obtain ⟨τ,ht,hχ⟩ := h
  let e := blockAxes σ k hs
  let f := blockAxes τ k ht
  have he := Q.blockRealization.inclusion_reindex e f
  have he' : (ρ.comp (Q.blockInclusion τ k ht)).comp
      (Matrix.reindexLieEquiv (e.trans f.symm)).toLieHom =
      ρ.comp (Q.blockInclusion σ k hs) := congrArg (fun z ↦ ρ.comp z) he
  have hm := matrix_hasInfinitesimalCharacter_reindex _ _ (hχ k) (e.trans f.symm)
  rwa [he'] at hm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
