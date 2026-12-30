import AlgebraicFPP.Symplectic.FibreRealization

/-! Restriction of a matrix realization to a union of entire eigenspaces. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}

/-- A family of axes indexed by J containing every axis of each
of its nonempty eigenspaces. -/
structure Selection (w : I → ℝ) (u : J → ℝ) where
  axis : J → I
  inj : Function.Injective axis
  weight : ∀ j, w (axis j) = u j
  full : ∀ i j, w i = u j → i ∈ Set.range axis

namespace Selection
variable (a : Selection w u)

def indicator (i : I) : ℝ := if i ∈ Set.range a.axis then 1 else 0

theorem indicator_one (i : I) : a.indicator i = 1 ↔ i ∈ Set.range a.axis := by
  by_cases h : i ∈ Set.range a.axis <;> simp [indicator,h]

def equiv : J ≃ {i // a.indicator i = 1} := Equiv.ofBijective
  (fun j ↦ ⟨a.axis j,(a.indicator_one _).mpr ⟨j,rfl⟩⟩)
  ⟨fun _ _ h ↦ a.inj (congrArg Subtype.val h),fun i ↦ by
    obtain ⟨j,hj⟩ := (a.indicator_one _).mp i.property
    exact ⟨j,Subtype.ext hj⟩⟩

theorem equiv_val (j : J) : (a.equiv j).val = a.axis j := rfl

theorem indicator_eq {i k : I} (h : w i = w k) : a.indicator i = a.indicator k := by
  have hmem : i ∈ Set.range a.axis ↔ k ∈ Set.range a.axis := by
    constructor
    · rintro ⟨j,rfl⟩
      exact a.full _ _ (h.symm.trans (a.weight j))
    · rintro ⟨j,rfl⟩
      exact a.full _ _ (h.trans (a.weight j))
  simp [indicator,hmem]

variable [Fintype I] [Fintype J]

local notation "A" => Matrix I I ℂ
local notation "B" => Matrix J J ℂ

theorem coarse {U : A} (h : Supported w U) : Supported a.indicator U :=
  fun i j hij ↦ h i j (fun he ↦ hij (a.indicator_eq he))

theorem restricted {U : A} (h : Supported w U) : Supported u (restrict a.equiv U) := by
  intro i j hij
  apply h (a.axis i) (a.axis j)
  rwa [a.weight,a.weight]

theorem extended {V : B} (h : Supported u V) : Supported w (extend a.equiv V) := by
  intro i j hij
  by_cases hi : a.indicator i = 1
  · by_cases hj : a.indicator j = 1
    · obtain ⟨k,rfl⟩ := (a.indicator_one _).mp hi
      obtain ⟨l,rfl⟩ := (a.indicator_one _).mp hj
      rw [a.weight,a.weight] at hij
      exact (congrArg (fun M : B ↦ M k l) (restrict_extend a.equiv V)).trans (h k l hij)
    · exact (extend_inside a.equiv V).2 j hj i
  · exact (extend_inside a.equiv V).1 i hi j

theorem extended_entry (V : B) (i j : J) :
    extend a.equiv V (a.axis i) (a.axis j) = V i j :=
  congrArg (fun M : B ↦ M i j) (restrict_extend a.equiv V)

end Selection
end ClassicalFPP.PolarRestriction.Fibre
