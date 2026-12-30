import AlgebraicFPP.Symplectic.LeviGram
import AlgebraicFPP.HCObject
import AlgebraicFPP.Symplectic.UnitaryIntervalInertia
import ClassicalFPP.RationalIsotypicEvaluation

/-! Two compact types on an inducing Harish–Chandra module. -/

noncomputable section
open Langlands.HarishChandra
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryBlockDatum ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

/-- The second compact type is the shifted type on the interval tensored
with lowest types on the remaining factors. The columns of the map pick
the compact vectors with the spectator vectors fixed. -/
structure UnitaryBlockDatum.InducingTypes where
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℂ B]
  l : Type
  [lieRing : LieRing l]
  [lieAlgebra : LieAlgebra ℂ l]
  pair : GKCoordinates B l
  [presentation : pair.Presentation]
  Z : HC.{0} presentation.pair
  conjugation : PairConjugation pair
  form : (ABPTV.inCoordinates presentation Z).InvariantHermitianForm conjugation
  lowest : LeviCompactType B
  shifted : LeviCompactType B
  positive : ∃ u : lowest.isotypic (ABPTV.inCoordinates presentation Z).coaction,
    0 < (form.toForm u u).re
  n : ℕ
  columns : (Fin n → ℂ) →ₗ[ℂ] shifted.isotypic (ABPTV.inCoordinates presentation Z).coaction

namespace UnitaryBlockDatum.InducingTypes

attribute [instance] ring hopf lieRing lieAlgebra presentation
variable (L : InducingTypes)

abbrev inducing := ABPTV.inCoordinates L.presentation L.Z

/-- The form on the interval is the pullback of the inducing form. -/
def gram : LocalForm :=
  LocalForm.ofLinearMap L.form.toForm L.form.hermitian
    ((L.shifted.isotypic L.inducing.coaction).subtype.comp L.columns)

/-- The simultaneous embeddings of Theorem 2.3 on the two types, before
either the sign or the absolute value of the common scalar is fixed. -/
def BottomLayer {V : Type} [AddCommGroup V] [Module ℂ V] (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (U W : Submodule ℂ V) : Prop :=
  ∃ c : ℝ, Nonempty (BottomLayerFormEmbedding L.form.toForm H c
    (L.lowest.isotypic L.inducing.coaction) U) ∧
    (L.shifted.Occurs L.inducing.coaction → Nonempty (BottomLayerFormEmbedding L.form.toForm H c
      (L.shifted.isotypic L.inducing.coaction) W))

private theorem absent (h : ¬ L.shifted.Occurs L.inducing.coaction) :
    L.shifted.isotypic L.inducing.coaction = ⊥ := by
  letI := L.shifted.action
  letI := L.inducing.coaction
  unfold LeviCompactType.isotypic
  refine eq_bot_iff.mpr (iSup_le fun f ↦ ?_)
  have hf : f.toLinearMap = 0 := by
    by_contra hf
    exact h ⟨f,hf⟩
  simp [hf]

theorem compare_indices {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (U W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hu : ∀ x ∈ U, x ≠ 0 → 0 < (H x x).re) (h : L.BottomLayer H U W) :
    inertia (matrixSesquilinear L.gram.gram) ⊤ ≤ inertia H W := by
  obtain ⟨c,⟨i⟩,j⟩ := h
  obtain ⟨u,hb⟩ := L.positive
  have hu' : u ≠ 0 := by
    intro e
    simp [e] at hb
  have hi : (i.map u : V) ≠ 0 := by
    intro e
    exact hu' (i.injective ((Subtype.ext e : i.map u = 0).trans i.map.map_zero.symm))
  have hc : 0 < c := i.scalar_pos u hb (hu _ (i.map u).property hi)
  by_cases ho : L.shifted.Occurs L.inducing.coaction
  · obtain ⟨e⟩ := j ho
    exact e.inertia_of_local_form hc L.form.hermitian L.columns
  have hzero (v : Fin L.n → ℂ) : (L.columns v : L.Z.obj.V) = 0 :=
    (L.absent ho).le (L.columns v).property
  refine inertia_le_of_scaled_diagonal 0 hc ?_
  intro v
  unfold gram
  rw [LocalForm.ofLinearMap_apply,LinearMap.comp_apply,Submodule.subtype_apply,hzero]
  simp

end UnitaryBlockDatum.InducingTypes
end ClassicalFPP
