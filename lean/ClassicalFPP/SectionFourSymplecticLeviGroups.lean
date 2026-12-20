import ClassicalFPP.SectionFourSymplecticLeviRealification

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "C" => Matrix I I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℝ

/-- The centralizer inside the actual original real symplectic group. -/
def signedSymplecticCentralizerGroup (ε : I → ℝ) : Subgroup (Matrix.symplecticGroup I ℝ) where
  carrier := {g | Commute g.val (signedSymplecticRotation ε)}
  one_mem' := Commute.one_left _
  mul_mem' := fun hg hh ↦ hg.mul_left hh
  inv_mem' := by
    intro g hg
    let u := ((Matrix.symplecticGroup I ℝ).subtype.toHomUnits) g
    have hu : Commute (u : M) (signedSymplecticRotation ε) := hg
    exact hu.units_inv_left

def signedUnitarySymplecticHom (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureGroup (Matrix.diagonal ε) →* signedSymplecticCentralizerGroup ε where
  toFun g := ⟨⟨signedComplexRealification ε hε (g.val : C),
    (signedComplexRealification_symplectic_iff ε hε _).mpr g.property⟩,
    signedComplexRealification_commute ε hε _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (signedComplexRealification ε hε)
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (signedComplexRealification ε hε) (g.val : C) (h.val : C)

/-- Every original symplectic centralizer element has unique unitary
defining coordinates. Both the original matrix and its inverse are retained. -/
theorem signedUnitarySymplecticHom_bijective (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) : Function.Bijective (signedUnitarySymplecticHom ε hε) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    exact signedComplexRealification_injective ε hε
      (congrArg (fun a : signedSymplecticCentralizerGroup ε ↦ a.val.val) he)
  · intro g
    obtain ⟨X, hX⟩ := exists_signedComplexRealification ε hε g.val.val g.property
    obtain ⟨Y, hY⟩ := exists_signedComplexRealification ε hε (g⁻¹).val.val (g⁻¹).property
    have hXY : X * Y = 1 := by
      apply signedComplexRealification_injective ε hε
      rw [map_mul, map_one, hX, hY]
      exact congrArg (fun a : signedSymplecticCentralizerGroup ε ↦ a.val.val) (mul_inv_cancel g)
    have hYX : Y * X = 1 := by
      apply signedComplexRealification_injective ε hε
      rw [map_mul, map_one, hX, hY]
      exact congrArg (fun a : signedSymplecticCentralizerGroup ε ↦ a.val.val) (inv_mul_cancel g)
    let u : Cˣ := ⟨X, Y, hXY, hYX⟩
    have hu : u ∈ unitarySignatureGroup (Matrix.diagonal ε) := by
      apply (signedComplexRealification_symplectic_iff ε hε X).mp
      rw [hX]
      exact g.val.property
    exact ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext hX)⟩

/-- The actual unitary group is the positive-block Levi in the original
real symplectic group, with no assumed centralizer identification. -/
def signedUnitarySymplecticEquiv (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    unitarySignatureGroup (Matrix.diagonal ε) ≃* signedSymplecticCentralizerGroup ε :=
  MulEquiv.ofBijective (signedUnitarySymplecticHom ε hε)
    (signedUnitarySymplecticHom_bijective ε hε)

theorem signedUnitarySymplecticEquiv_matrix (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (g : unitarySignatureGroup (Matrix.diagonal ε)) :
    (signedUnitarySymplecticEquiv ε hε g).val.val =
      signedComplexRealification ε hε (g.val : C) := rfl

/-- The defining complex representation of the actual original Levi. -/
def originalSymplecticLeviDefining (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signedSymplecticCentralizerGroup ε →* Matrix.GeneralLinearGroup I ℂ :=
  (unitarySignatureGroup (Matrix.diagonal ε)).subtype.comp
    (signedUnitarySymplecticEquiv ε hε).symm.toMonoidHom

theorem originalSymplecticLeviDefining_faithful (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) :
    Function.Injective (originalSymplecticLeviDefining ε hε) :=
  Subtype.val_injective.comp (signedUnitarySymplecticEquiv ε hε).symm.injective

theorem originalSymplecticLeviDefining_matrix (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (g : signedSymplecticCentralizerGroup ε) :
    signedComplexRealification ε hε (originalSymplecticLeviDefining ε hε g : C) =
      g.val.val := by
  have h := (signedUnitarySymplecticEquiv ε hε).apply_symm_apply g
  exact congrArg (fun a : signedSymplecticCentralizerGroup ε ↦ a.val.val) h

theorem originalSymplecticLeviDefining_unitary (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (g : signedSymplecticCentralizerGroup ε) :
    star (originalSymplecticLeviDefining ε hε g : C) *
        (Matrix.diagonal ε).map (algebraMap ℝ ℂ) *
        (originalSymplecticLeviDefining ε hε g : C) =
      (Matrix.diagonal ε).map (algebraMap ℝ ℂ) :=
  ((signedUnitarySymplecticEquiv ε hε).symm g).property

end ClassicalFPP.SectionFour
