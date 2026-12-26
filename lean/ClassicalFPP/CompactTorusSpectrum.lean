import ClassicalFPP.CompactTorusRealPoints

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace ClassicalFPP.CompactTorus

universe u

variable (d : Type) [Fintype d]

set_option quotPrecheck false

local notation "A₀" => realAlgebra (d → ℤ)
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "χ" => (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm

private local instance : TopologicalSpace K := realPointsTopology X
private local instance : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := X)
private local instance : T2Space K := realPoints_t2Space X

/-- Distinct compact-torus elements give distinct real evaluations. -/
theorem realPointHom_injective : Function.Injective (realPointHom d) := by
  classical
  intro t s h
  have hr : realEvaluation d t.toAdd = realEvaluation d s.toAdd := congrArg WithConv.ofConv h
  have he : evaluation d t.toAdd = evaluation d s.toAdd := by
    apply AlgHom.ext
    intro a
    obtain ⟨x, rfl⟩ := (realBaseChange (d → ℤ)).surjective a
    have hx := congrArg (fun r : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ r x) hr
    change evaluation d t.toAdd ((realBaseChange (d → ℤ)).toAlgEquiv x) =
      evaluation d s.toAdd ((realBaseChange (d → ℤ)).toAlgEquiv x)
    simpa only [complexPoint_realEvaluation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using hx
  apply Multiplicative.toAdd.injective
  funext i
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have hi := DFunLike.congr_fun he (AddMonoidAlgebra.single (Pi.single i 1) 1)
  simpa only [evaluation_single, one_mul, UnitAddTorus.mFourier_single, fourier_one] using hi

/-- The descended Fourier evaluations as points of the original real spectrum. -/
def spectrumPointHom : Multiplicative (UnitAddTorus d) →* K :=
  (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).toMonoidHom.comp (realPointHom d)

theorem spectrumPointHom_injective : Function.Injective (spectrumPointHom d) :=
  (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).injective.comp (realPointHom_injective d)

@[simp] theorem spectrumPointHom_coordinate (t : Multiplicative (UnitAddTorus d)) (a : A₀) :
    (χ (spectrumPointHom d t)).ofConv a = realEvaluation d t.toAdd a := by
  change ((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm
    (Spec.mapMulEquiv (realPointHom d t))).ofConv a = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem continuous_spectrumPointHom : Continuous (spectrumPointHom d) := by
  apply (continuous_realPoints_iff X _).mpr
  intro f
  have hf := (continuous_realEvaluation d ((ΓSpecIso (.of A₀)).hom f)).comp
    continuous_toAdd
  apply hf.congr
  intro t
  simpa only [spectrumPointHom_coordinate, Iso.hom_inv_id_apply, Function.comp_apply] using
    spec_coordinate_eq_evaluation A₀ (spectrumPointHom d t) ((ΓSpecIso (.of A₀)).hom f)

/-- The concrete compact subgroup of real spectrum points. -/
def compactSubgroup : Subgroup K := (spectrumPointHom d).range

theorem compactSubgroup_isCompact : IsCompact ((compactSubgroup d : Subgroup K) : Set K) :=
  isCompact_range (continuous_spectrumPointHom d)

/-- This compact subgroup separates the original real coordinate algebra. -/
theorem compactSubgroup_separating (a b : A₀)
    (h : ∀ p : compactSubgroup d, (χ (p : K)).ofConv a = (χ (p : K)).ofConv b) : a = b := by
  apply realEvaluation_separating d
  intro t
  simpa only [spectrumPointHom_coordinate, toAdd_ofAdd] using
    h ⟨spectrumPointHom d (.ofAdd t), ⟨.ofAdd t, rfl⟩⟩

private local instance : CompactSpace (compactSubgroup d) :=
  isCompact_iff_compactSpace.mp (compactSubgroup_isCompact d)
private local instance : MeasurableSpace (compactSubgroup d) := borel (compactSubgroup d)
private local instance : BorelSpace (compactSubgroup d) := ⟨rfl⟩

/-- The actual real compact-torus evaluations establish linear reductivity of its complexification. -/
theorem realComplexification_isLinearlyReductive :
    RationalComodule.IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀) :=
  CompactRealPoints.isLinearlyReductive_of_realSeparation A₀ (compactSubgroup d)
    (compactSubgroup_separating d)

/-- Complete reducibility holds for every rational representation, including in infinite dimension. -/
theorem pointRepresentation_semisimple {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    Representation.IsSemisimpleRepresentation (RationalComodule.pointRepresentation c) :=
  RationalComodule.pointRepresentation_semisimple
    (fun a b h ↦ complexPoint_separating d a b (fun _ ↦ h _))
    (realComplexification_isLinearlyReductive d) c

end ClassicalFPP.CompactTorus
