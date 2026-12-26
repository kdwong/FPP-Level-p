import ClassicalFPP.SpinAxisSpan
import Mathlib.LinearAlgebra.FreeModule.Basic

noncomputable section

open CliffordAlgebra Module Langlands.RealCoveringGroups
open scoped BigOperators

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

local notation "Q" => form I
local notation "b" => Pi.basisFun ℂ I
local notation "B" => complexCliffordOrderedBasis Q b
local notation "E" => cliffordMonomialSquareExponent

/-- The normalized volume of an ordered coordinate subspace. -/
def coordinateSubsetVolume (s : Finset I) : CliffordAlgebra Q :=
  Complex.I ^ E s.card • B s

theorem coordinateSubsetVolume_sq (s : Finset I) :
    coordinateSubsetVolume s * coordinateSubsetVolume s = 1 := by
  rw [coordinateSubsetVolume, smul_mul_smul_comm, ← mul_pow, Complex.I_mul_I,
    complexCliffordOrderedBasis_sq Q b form_ortho form_coordinate,
    smul_smul, ← mul_pow]
  norm_num

theorem coordinateSubsetVolume_univ :
    coordinateSubsetVolume (Finset.univ : Finset I) = normalizedCoordinateCliffordVolume Q b := by
  simp only [coordinateSubsetVolume, normalizedCoordinateCliffordVolume, Finset.card_univ]

/-- The singleton Clifford monomial is the original coordinate vector. -/
theorem orderedBasis_singleton (i : I) : B {i} = CliffordAlgebra.ι Q (b i) := by
  rw [orderedBasis_as_product]
  have he (k : Fin ({i} : Finset I).card) :
      (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := ({i} : Finset I)) rfl) k : I) = i :=
    Finset.mem_singleton.mp
      (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := ({i} : Finset I)) rfl) k).property
  simp_rw [he]
  simp

/-- The orientation sign of a coordinate subset followed by its ordered complement. -/
theorem exteriorComplementSign_eq_one_or_neg_one (s : Finset I) :
    exteriorComplementSign b s = 1 ∨ exteriorComplementSign b s = -1 := by
  let S : Set.powersetCard I s.card := Set.powersetCard.ofCard rfl
  let T : Set.powersetCard I (sᶜ).card := Set.powersetCard.ofCard rfl
  have hd : Disjoint S.val T.val := disjoint_compl_right
  have hu : (Set.powersetCard.disjUnion hd).val = Finset.univ := by ext i; simp [S, T]
  have h := ExteriorAlgebra.basis_mul_of_disjoint b S T hd
  change (b).ExteriorAlgebra s * (b).ExteriorAlgebra sᶜ = _ at h
  rw [hu] at h
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with hs | hs
  · left; simp [exteriorComplementSign, h, hs]
  · right; simp [exteriorComplementSign, h, hs]

theorem exteriorComplementSign_sq (s : Finset I) :
    exteriorComplementSign b s * exteriorComplementSign b s = 1 := by
  rcases exteriorComplementSign_eq_one_or_neg_one s with h | h <;> simp [h]

/-- The exact sign relating the axis convention to the ordered residual volume. -/
def residualVolumePhase (i₀ : I) : ℂ :=
  (-1 : ℂ) ^ (Fintype.card I / 2 + 1) * exteriorComplementSign b {i₀}

theorem residualVolumePhase_sq (i₀ : I) : residualVolumePhase i₀ * residualVolumePhase i₀ = 1 := by
  unfold residualVolumePhase
  rw [mul_mul_mul_comm, exteriorComplementSign_sq, mul_one, ← mul_pow]
  norm_num

private theorem volumePhase_odd (ho : Odd (Fintype.card I)) (i₀ : I) :
    Complex.I ^ (E (Fintype.card I) + 1) =
      (-1 : ℂ) ^ (Fintype.card I / 2 + 1) * Complex.I ^ E (({i₀} : Finset I)ᶜ).card := by
  obtain ⟨r, hr⟩ := ho
  have hn : Fintype.card I = 2 * r + 1 := by omega
  have hm : (({i₀} : Finset I)ᶜ).card = 2 * r := by simp [Finset.card_compl, hn]
  rw [hm, hn, show (2 * r + 1) / 2 = r by omega]
  have hE : E (2 * r + 1) = E (2 * r) + (2 * r + 1) := Finset.sum_range_succ _ _
  rw [hE, show E (2 * r) + (2 * r + 1) + 1 = E (2 * r) + 2 * (r + 1) by omega,
    pow_add, pow_mul, Complex.I_sq, mul_comm]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- The normalized volume of the ordered hyperplane perpendicular to the fixed axis. -/
def residualVolume (i₀ : I) : Module.End ℂ X := F (coordinateSubsetVolume ({i₀} : Finset I)ᶜ)

theorem residualVolume_sq (i₀ : I) : residualVolume F i₀ * residualVolume F i₀ = 1 := by
  rw [residualVolume, ← map_mul, coordinateSubsetVolume_sq, map_one]

/-- The residual volume retains both the original axis and the full ambient volume. -/
theorem axisInvolution_mul_volume (ho : Odd (Fintype.card I)) (i₀ : I) :
    axisInvolution F i₀ * volume F = residualVolumePhase i₀ • residualVolume F i₀ := by
  have h := congrArg F (cliffordBasis_mul_normalizedVolume Q b form_ortho form_coordinate {i₀})
  rw [orderedBasis_singleton] at h
  have hE : E 1 = 1 := by norm_num [cliffordMonomialSquareExponent]
  rw [map_mul] at h
  change coordinate F i₀ * volume F = _ at h
  simp only [map_smul, Finset.card_singleton, hE, pow_one, smul_smul] at h
  calc
    axisInvolution F i₀ * volume F = (-Complex.I) • (coordinate F i₀ * volume F) := by
      rw [axisInvolution, smul_mul_assoc]
    _ = (Complex.I ^ (E (Fintype.card I) + 1) * exteriorComplementSign b {i₀}) • F (B ({i₀} : Finset I)ᶜ) := by
      rw [h, smul_smul]
      congr 1
      rw [pow_succ]
      ring
    _ = residualVolumePhase i₀ • residualVolume F i₀ := by
      rw [volumePhase_odd ho i₀]
      simp only [residualVolumePhase, residualVolume, coordinateSubsetVolume, map_smul, smul_smul]
      congr 1
      ring

/-- Conversely, the axis and ambient volume recover the normalized residual volume. -/
theorem residualVolume_eq_axis_mul_volume (ho : Odd (Fintype.card I)) (i₀ : I) :
    residualVolume F i₀ = residualVolumePhase i₀ • (axisInvolution F i₀ * volume F) := by
  rw [axisInvolution_mul_volume F ho i₀, smul_smul, residualVolumePhase_sq, one_smul]

end ClassicalFPP.SpinClifford
