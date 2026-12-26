import ClassicalFPP.SectionSixOriginalUnitarySpinCover
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Descent of genuine inducing characters on actual subgroups of
the original real unitary Spin pullback. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def originalUnitarySpinDeck (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryPullback n d :=
  Classical.choose (exists_unique_original_unitary_spin_coordinates n hn d hd 1 (-1) (by simp))

theorem originalUnitarySpinDeck_coordinates (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryProjection n d (originalUnitarySpinDeck n hn d hd) = 1 ∧
      realSpinHalfDeterminant n d hd (originalUnitarySpinDeck n hn d hd) = -1 :=
  (Classical.choose_spec (exists_unique_original_unitary_spin_coordinates n hn d hd 1 (-1) (by simp))).1

private theorem polarizedCliffordLift_one_neg_one (n : ℕ) :
    polarizedCliffordLift n 1 (-1) = (-1 : (CliffordAlgebra (spinPolarizationForm n))ˣ) := by
  apply Units.ext
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply, Units.val_neg, Units.val_one, map_neg, map_one]
  apply LinearMap.ext
  intro x
  rw [polarizedCliffordLift_action]
  simp only [Units.val_one, Units.val_neg]
  rw [Matrix.toLin'_one, ExteriorAlgebra.map_id]
  simp

/-- The deck element defined by the actual coordinates is precisely
the original Clifford scalar minus one. -/
theorem originalUnitarySpinDeck_scalar (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) :
    (((originalUnitarySpinDeck n hn d hd).val : spinGroup (realUnitarySpinForm n d)) :
      CliffordAlgebra (realUnitarySpinForm n d)) = -1 := by
  apply realSpinPolarizationClifford_injective n d hd
  have h := realSpinUnitary_clifford_lift n d hd (originalUnitarySpinDeck n hn d hd)
  rw [(originalUnitarySpinDeck_coordinates n hn d hd).1,
    (originalUnitarySpinDeck_coordinates n hn d hd).2] at h
  change realSpinPolarizationUnits n d (originalUnitarySpinDeck n hn d hd).val =
    polarizedCliffordLift n 1 (-1) at h
  rw [polarizedCliffordLift_one_neg_one] at h
  have hh := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at hh
  rw [map_neg, map_one]
  exact hh

theorem originalUnitarySpinProjection_kernel (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d)
    (hs : realSpinUnitaryProjection n d s = 1) :
    s = 1 ∨ s = originalUnitarySpinDeck n hn d hd := by
  have hsq : (realSpinHalfDeterminant n d hd s : ℂ) ^ 2 = 1 := by
    rw [realSpinHalfDeterminant_square, hs]
    simp
  rcases sq_eq_one_iff.mp hsq with hz | hz
  · left
    apply realSpinUnitary_coordinates_injective n d hd
    apply Prod.ext
    · simpa only [map_one] using hs
    · apply Units.ext
      simpa only [map_one, Units.val_one] using hz
  · right
    apply realSpinUnitary_coordinates_injective n d hd
    apply Prod.ext
    · exact hs.trans (originalUnitarySpinDeck_coordinates n hn d hd).1.symm
    · change realSpinHalfDeterminant n d hd s =
        realSpinHalfDeterminant n d hd (originalUnitarySpinDeck n hn d hd)
      rw [(originalUnitarySpinDeck_coordinates n hn d hd).2]
      exact Units.ext hz

def unitarySpinInducingImage (n : ℕ) (d : Fin n → ℝ)
    (L : Subgroup (realSpinUnitaryPullback n d)) :
    Subgroup (unitarySignatureGroup (Matrix.diagonal d)) := L.map (realSpinUnitaryProjection n d)

def unitarySpinInducingProjection (n : ℕ) (d : Fin n → ℝ)
    (L : Subgroup (realSpinUnitaryPullback n d)) : L →* unitarySpinInducingImage n d L where
  toFun s := ⟨realSpinUnitaryProjection n d s.val, ⟨s.val, s.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' s t := Subtype.ext (map_mul _ s.val t.val)

theorem unitarySpinInducingProjection_surjective (n : ℕ) (d : Fin n → ℝ)
    (L : Subgroup (realSpinUnitaryPullback n d)) :
    Function.Surjective (unitarySpinInducingProjection n d L) := by
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hπ⟩ := hx
  exact ⟨⟨s, hs⟩, Subtype.ext hπ⟩

/-- A genuine character of an actual inducing subgroup descends
uniquely after division by the constructed half-determinant. -/
theorem exists_unique_genuine_inducing_character_descent (n : ℕ) (hn : 0 < n)
    (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1)
    (L : Subgroup (realSpinUnitaryPullback n d))
    (hdeck : originalUnitarySpinDeck n hn d hd ∈ L)
    (ψ : L →* ℂˣ) (hgenuine : ψ ⟨originalUnitarySpinDeck n hn d hd, hdeck⟩ = -1) :
    ∃! χ : unitarySpinInducingImage n d L →* ℂˣ,
      χ.comp (unitarySpinInducingProjection n d L) =
        ψ * ((realSpinHalfDeterminant n d hd).comp L.subtype)⁻¹ := by
  let p := unitarySpinInducingProjection n d L
  let φ : L →* ℂˣ := ψ * ((realSpinHalfDeterminant n d hd).comp L.subtype)⁻¹
  have hker : p.ker ≤ φ.ker := by
    intro s hs
    have hπ : realSpinUnitaryProjection n d s.val = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hs)
    apply MonoidHom.mem_ker.mpr
    change ψ s * (realSpinHalfDeterminant n d hd s.val)⁻¹ = 1
    rcases originalUnitarySpinProjection_kernel n hn d hd s.val hπ with hs1 | hsdeck
    · have h : s = 1 := Subtype.ext hs1
      rw [h, map_one, show (1 : L).val = 1 from rfl, map_one, inv_one, mul_one]
    · have h : s = ⟨originalUnitarySpinDeck n hn d hd, hdeck⟩ := Subtype.ext hsdeck
      rw [h, hgenuine]
      change (-1 : ℂˣ) * (realSpinHalfDeterminant n d hd (originalUnitarySpinDeck n hn d hd))⁻¹ = 1
      rw [(originalUnitarySpinDeck_coordinates n hn d hd).2, mul_inv_cancel]
  have hsurj := unitarySpinInducingProjection_surjective n d L
  let χ : unitarySpinInducingImage n d L →* ℂˣ := p.liftOfSurjective hsurj ⟨φ, hker⟩
  have hcomp : χ.comp p = φ :=
    congrArg Subtype.val ((p.liftOfSurjective hsurj).symm_apply_apply ⟨φ, hker⟩)
  refine ⟨χ, hcomp, ?_⟩
  intro χ' hχ'
  apply MonoidHom.ext
  intro x
  obtain ⟨s, rfl⟩ := hsurj x
  exact congrArg (fun f : L →* ℂˣ ↦ f s) (hχ'.trans hcomp.symm)

end ClassicalFPP.SectionSix
