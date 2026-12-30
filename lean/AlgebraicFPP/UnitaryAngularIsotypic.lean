import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAngularExtremal

/-! Stability of the indicated isotypic space under compact matrix brackets. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation "B₀" => ℂ ⊗[ℝ] A
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)

theorem compact_action_mem (X : Representations.{0} P) (δ : CompactType A)
    (D : K) {w : X.V} (hw : w ∈ δ.isotypic X.coaction) :
    X.action (P.inclusion D) w ∈ δ.isotypic X.coaction := by
  letI := δ.action
  letI := X.coaction
  suffices h : δ.isotypic X.coaction ≤
      (δ.isotypic X.coaction).comap (X.action (P.inclusion D)) from h hw
  unfold CompactType.isotypic
  refine iSup_le fun f v hv ↦ ?_
  obtain ⟨u,rfl⟩ := hv
  rw [Submodule.mem_comap]
  apply (le_iSup (fun z : TauCeti.Comodule.Hom ℂ (B₀) (Vᶜ δ) X.V ↦
    LinearMap.range z.toLinearMap) f)
  rw [X.differential]
  exact ⟨typeLie δ D u,(differential_natural D f u).symm⟩

theorem AngularMap.bracket_mem {ν : UnitaryWeight p q} (hν : ν.IsDominantIntegral)
    {f : (M) →ₗ[ℂ] (F.representation d).V} (hf : AngularMap C d f)
    {Z : M} (hZ : Z ∈ UnitarySection.compact (UnitarySection.row p q))
    {w : M} (hw : f w ∈ F.weightSpace d ν hν) :
    f ⁅Z,w⁆ ∈ F.weightSpace d ν hν := by
  obtain ⟨D,rfl⟩ := (C.compactMatrixMap_range Z).mpr hZ
  have h := compact_action_mem (F.representation d) (F.compactType ν hν) D hw
  rw [hf D w] at h
  have hs := (F.weightSpace d ν hν).smul_mem (d.angularTrace 0 (C.compactMatrixMap D)) hw
  have ht := (F.weightSpace d ν hν).sub_mem h hs
  simpa only [add_sub_cancel_left] using ht

theorem compact_single (i j : I) (he : row p q i = row p q j) :
    single i j (1:ℂ) ∈ UnitarySection.compact (row p q) := by
  intro a b hab
  have hn : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact hab he
  change Matrix.single i j (1 : ℂ) a b = 0
  simp only [Matrix.single, Matrix.of_apply, if_neg hn]

end UnitaryMatrixCoordinates

end ClassicalFPP
