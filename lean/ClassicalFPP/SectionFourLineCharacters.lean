import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual diagonal sign characters on the central exterior power
in Lemma 4.4, with one-dimensional character spaces. -/

noncomputable section
open Module Set Langlands.RealCoveringGroups
open scoped BigOperators Classical

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "W[" k "]" => (⋀[ℂ]^k (I → ℂ))
local notation "b[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ I)

def lineSignCharacter (S : Finset I) : (I → ℤˣ) →* ℂ where
  toFun ε := ∏ i ∈ S, ((ε i : ℤ) : ℂ)
  map_one' := by simp
  map_mul' ε η := by simp [Pi.mul_apply, Finset.prod_mul_distrib]

def exteriorLineSignAction (k : ℕ) (ε : I → ℤˣ) : Module.End ℂ W[k] :=
  exteriorPower.map k (Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℂ))).toLin'

theorem exteriorLineSign_basis (k : ℕ) (ε : I → ℤˣ) (S : powersetCard I k) :
    exteriorLineSignAction k ε (b[k] S) = lineSignCharacter S.val ε • b[k] S :=
  exteriorPower_diagonal_basis k (fun i ↦ ((ε i : ℤ) : ℂ)) S

def exteriorLineSignRepresentation (k : ℕ) : Representation ℂ (I → ℤˣ) W[k] where
  toFun := exteriorLineSignAction k
  map_one' := by
    apply b[k].ext
    intro S
    change exteriorLineSignAction k 1 (b[k] S) = b[k] S
    rw [exteriorLineSign_basis, map_one, one_smul]
  map_mul' ε η := by
    apply b[k].ext
    intro S
    change exteriorLineSignAction k (ε * η) (b[k] S) =
      exteriorLineSignAction k ε (exteriorLineSignAction k η (b[k] S))
    simp only [exteriorLineSign_basis, map_smul, map_mul, smul_smul]
    rw [mul_comm]

theorem lineSignCharacter_single (S : Finset I) (i : I) :
    lineSignCharacter S (Pi.mulSingle i (-1 : ℤˣ)) = if i ∈ S then -1 else 1 := by
  change (∏ j ∈ S, (((Pi.mulSingle i (-1 : ℤˣ) : I → ℤˣ) j : ℤ) : ℂ)) = _
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.prod_eq_single_of_mem i hi]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.mulSingle_eq_of_ne hji]

theorem lineSignCharacter_distinct {S T : Finset I} (hST : S ≠ T) :
    ∃ ε : I → ℤˣ, lineSignCharacter S ε ≠ lineSignCharacter T ε := by
  have hx : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra! hn
    exact hST (Finset.ext hn)
  obtain ⟨i, hi⟩ := hx
  refine ⟨Pi.mulSingle i (-1), ?_⟩
  rw [lineSignCharacter_single, lineSignCharacter_single]
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all <;> norm_num

theorem exteriorLineSign_coordinate (k : ℕ) (ε : I → ℤˣ)
    (S : powersetCard I k) (v : W[k]) :
    b[k].coord S (exteriorLineSignAction k ε v) =
      lineSignCharacter S.val ε * b[k].coord S v := by
  have he : (b[k].coord S).comp (exteriorLineSignAction k ε) =
      lineSignCharacter S.val ε • b[k].coord S := by
    apply b[k].ext
    intro T
    change b[k].coord S (exteriorLineSignAction k ε (b[k] T)) =
      lineSignCharacter S.val ε • b[k].coord S (b[k] T)
    rw [exteriorLineSign_basis, map_smul]
    by_cases h : T = S
    · subst T
      simp [Basis.coord_apply]
    · simp [Basis.coord_apply, h, Ne.symm h]
  exact LinearMap.congr_fun he v

def exteriorLineCharacterSpace {k : ℕ} (S : powersetCard I k) : Submodule ℂ W[k] where
  carrier := {v | ∀ ε : I → ℤˣ,
    exteriorLineSignAction k ε v = lineSignCharacter S.val ε • v}
  zero_mem' := by intro ε; simp
  add_mem' hv hw := by intro ε; rw [map_add, hv ε, hw ε, smul_add]
  smul_mem' a v hv := by intro ε; rw [map_smul, hv ε, smul_comm]

theorem exteriorLineCharacterSpace_eq_span {k : ℕ} (S : powersetCard I k) :
    exteriorLineCharacterSpace S = ℂ ∙ b[k] S := by
  apply le_antisymm
  · intro v hv
    have hcoord (T : powersetCard I k) (hTS : T ≠ S) : b[k].coord T v = 0 := by
      have hset : T.val ≠ S.val := fun h ↦ hTS (Subtype.ext h)
      obtain ⟨ε, hε⟩ := lineSignCharacter_distinct hset
      have he := congrArg (b[k].coord T) (hv ε)
      rw [exteriorLineSign_coordinate, map_smul, smul_eq_mul] at he
      have hz : (lineSignCharacter T.val ε - lineSignCharacter S.val ε) * b[k].coord T v = 0 := by
        linear_combination he
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hε)
    have he : v = b[k].coord S v • b[k] S := by
      apply b[k].repr.injective
      ext T
      by_cases h : T = S
      · subst T
        simp [Basis.coord_apply]
      · have hz := hcoord T h
        change b[k].repr v T = 0 at hz
        simp [hz, h, Ne.symm h]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    intro ε
    exact exteriorLineSign_basis k ε S

theorem exteriorLineCharacterSpace_finrank {k : ℕ} (S : powersetCard I k) :
    Module.finrank ℂ (exteriorLineCharacterSpace S) = 1 := by
  rw [exteriorLineCharacterSpace_eq_span]
  exact finrank_span_singleton (b[k].ne_zero S)

end ClassicalFPP.SectionFour
