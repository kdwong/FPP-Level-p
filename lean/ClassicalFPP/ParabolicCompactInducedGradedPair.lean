import ClassicalFPP.ParabolicCompactInducedQuotient
import ClassicalFPP.PairKernels

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.Comodule TauCeti.UniversalEnvelopingAlgebra Module

namespace ClassicalFPP.Representations.StableSubmodule

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations.{u} P}
  (A S : X.StableSubmodule)

/-- The inclusion between two nested stable submodules. -/
def inclusionMorphism
    (h : letI := (X).coaction; A.carrier.toSubmodule ≤ S.carrier.toSubmodule) :
    A.asGK ⟶ S.asGK := by
  letI := (X).coaction
  let j := Submodule.inclusion h
  refine ofMap j (intertwines_of_injective_comp S.inclusion_intertwines Subtype.val_injective ?_)
  change A.asGK.Intertwines X A.inclusion
  exact A.inclusion_intertwines

theorem range_inclusionMorphism
    (h : letI := (X).coaction; A.carrier.toSubmodule ≤ S.carrier.toSubmodule) :
    letI := (X).coaction
    LinearMap.range (linearMap (inclusionMorphism A S h)) =
      A.carrier.toSubmodule.comap S.inclusion := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

end ClassicalFPP.Representations.StableSubmodule

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p k : LieSubalgebra ℂ g) {Q : GKCoordinates B g} [Q.Presentation] (Pp : GKCoordinates B p) [Pp.Presentation] (M : GKCoordinates B k) [M.Presentation]
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hPp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hpa : (p.incl.toLinearMap.rTensor B).comp Pp.adjoint.coact = Q.adjoint.coact.comp p.incl.toLinearMap)
  (hpi : p.incl.comp Pp.inclusion = Q.inclusion)
  (hka : (k.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp k.incl.toLinearMap)
  (hki : k.incl.comp M.inclusion = Q.inclusion)
  (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
    ⁅Q.inclusion t, x⁆)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} M)

local notation "X" => (lieInductionFunctor k Q M hQ hka hki hQd).obj T
local notation "Xₚ" => (restrictLieFunctor p.incl hpi hpa).obj X
local notation:max "S" n:arg => parabolicInducedStableSubmodule p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation:max "F" n:arg => parabolicInducedFiltration p k T.action n
local notation:max "G" n:arg => compactLieInducedFiltration k T.action n

/-- The filtration term preceding a fixed transverse degree. -/
def parabolicInducedPreviousStableSubmodule : ℕ → (Xₚ).StableSubmodule
  | 0 => linearKernel (𝟙 Xₚ)
  | n + 1 => S n

local notation:max "Prev" n:arg => parabolicInducedPreviousStableSubmodule p k Pp M hQ hPp hpa hpi hka hki hQd hB T n

theorem parabolicInducedPrevious_le (n : ℕ) :
    letI := (Xₚ).coaction
    (Prev n).carrier.toSubmodule ≤ (S n).carrier.toSubmodule := by
  cases n with
  | zero =>
    change LinearMap.ker (LinearMap.id : (Xₚ).V →ₗ[ℂ] (Xₚ).V) ≤ _
    rw [LinearMap.ker_id]
    exact bot_le
  | succ n => exact parabolicInducedFiltration_mono p k T.action n.le_succ

/-- The inclusion from the previous filtration term into the current one. -/
def parabolicInducedPreviousMap (n : ℕ) : (Prev n).asGK ⟶ (S n).asGK :=
  StableSubmodule.inclusionMorphism (Prev n) (S n)
    (parabolicInducedPrevious_le p k Pp M hQ hPp hpa hpi hka hki hQd hB T n)

local notation:max "previousMap" n:arg =>
  parabolicInducedPreviousMap p k Pp M hQ hPp hpa hpi hka hki hQd hB T n

/- The actual graded joint module and its quotient map. -/
abbrev parabolicInducedGradedPair (n : ℕ) := (linearImage (previousMap n)).quotientGK
abbrev parabolicInducedGradedMap (n : ℕ) := cokernelProjection (previousMap n)

local notation:max "Y" n:arg => parabolicInducedGradedPair p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation:max "π" n:arg => parabolicInducedGradedMap p k Pp M hQ hPp hpa hpi hka hki hQd hB T n

section Coordinates

variable {I J : Type u}
  (E : ((lieInductionFunctor k Q M hQ hka hki hQd).obj T).V ≃ₗ[ℂ]
    (((I →₀ ℕ) × (J →₀ ℕ)) →₀ T.V))

local notation "δ" => (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree)
local notation:max "Z" n:arg => finsuppDegreePiece (k := ℂ) (V := T.V) δ n

variable (hF : ∀ n, parabolicInducedFiltration p k T.action n =
  (finsuppDegreeBound (k := ℂ) (V := T.V) (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree) n).comap
    E.toLinearMap)

private def gradedLinearProjection (n : ℕ) : (S n).asGK.V →ₗ[ℂ] Z n :=
  ((finsuppDegreeProjection (k := ℂ) δ n).comp (E.toLinearMap.comp (S n).inclusion)).codRestrict _
    (fun x ↦ (Finsupp.mem_supported' ℂ _).mpr (fun i hi ↦ by
      change δ i ≠ n at hi
      exact finsuppDegreeProjection_apply (k := ℂ) δ n (E x.val) i |>.trans (if_neg hi)))

local notation:max "q" n:arg => gradedLinearProjection p k Pp M hQ hPp hpa hpi hka hki hQd hB T E n

include hF in
private theorem gradedLinearProjection_surjective (n : ℕ) : Function.Surjective (q n) := by
  intro z
  have hz : E.symm z.val ∈ F n := by
    rw [hF n]
    change E (E.symm z.val) ∈ finsuppDegreeBound (k := ℂ) δ n
    rw [E.apply_symm_apply]
    exact (Finsupp.mem_supported ℂ _).mpr
      (fun i hi ↦ le_of_eq ((Finsupp.mem_supported ℂ _).mp z.property hi))
  refine ⟨⟨E.symm z.val, hz⟩, Subtype.ext ?_⟩
  change finsuppDegreeProjection (k := ℂ) δ n (E (E.symm z.val)) = z.val
  rw [E.apply_symm_apply]
  exact finsuppDegreeProjection_of_mem_piece (k := ℂ) δ z.property

include hF in
private theorem gradedLinearProjection_ker (n : ℕ) :
    LinearMap.ker (q n) = LinearMap.ker (linearMap (π n)) := by
  let _ := (Xₚ).coaction
  rw [ker_cokernelProjection]
  unfold parabolicInducedPreviousMap
  rw [StableSubmodule.range_inclusionMorphism]
  ext x
  change q n x = 0 ↔ x.val ∈ (Prev n).carrier.toSubmodule
  have hx : ∀ a ∈ (E x.val).support, δ a ≤ n :=
    (Finsupp.mem_supported ℂ _).mp (show x.val ∈ (finsuppDegreeBound (k := ℂ) δ n).comap E.toLinearMap
      from (hF n) ▸ (show x.val ∈ F n from x.property))
  have hq (a : (I →₀ ℕ) × (J →₀ ℕ)) :
      (q n x : ((I →₀ ℕ) × (J →₀ ℕ)) →₀ T.V) a = if δ a = n then E x.val a else 0 :=
    finsuppDegreeProjection_apply (k := ℂ) δ n (E x.val) a
  have e : q n x = 0 ↔ ∀ a ∈ (E x.val).support, δ a < n := by
    constructor
    · intro hz a ha
      refine lt_of_le_of_ne (hx a ha) (fun he ↦ ?_)
      have hh := congrArg (fun y : Z n ↦ y.val a) hz
      change (q n x).val a = 0 at hh
      rw [hq a, if_pos he] at hh
      exact Finsupp.mem_support_iff.mp ha hh
    · intro ht
      apply Subtype.ext
      ext a
      change (q n x).val a = 0
      rw [hq a]
      by_cases hd : δ a = n
      · rw [if_pos hd]
        exact Finsupp.notMem_support_iff.mp (fun ha ↦ (ne_of_lt (ht a ha)) hd)
      · rw [if_neg hd]
  rw [e]
  cases n with
  | zero =>
    change _ ↔ x.val ∈ LinearMap.ker (LinearMap.id : (Xₚ).V →ₗ[ℂ] (Xₚ).V)
    rw [LinearMap.ker_id, Submodule.mem_bot]
    have hzero : E x.val = 0 ↔ x.val = 0 := E.map_eq_zero_iff
    constructor
    · intro hx
      apply hzero.mp
      ext a
      exact Finsupp.notMem_support_iff.mp (fun ha ↦ (Nat.not_lt_zero _) (hx a ha))
    · intro he
      simp [hzero.mpr he]
  | succ n =>
    change _ ↔ x.val ∈ F n
    rw [hF n]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ Nat.lt_succ_iff

/-- Linear coordinates of the original pair quotient, specified through
the actual cokernel projection. -/
def parabolicInducedGradedCoordinates (n : ℕ) : (Y n).V ≃ₗ[ℂ] Z n :=
  ((linearMap (π n)).quotKerEquivOfSurjective (cokernelProjection_surjective (previousMap n))).symm.trans
    ((Submodule.quotEquivOfEq _ _
      (gradedLinearProjection_ker p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n).symm).trans
      ((q n).quotKerEquivOfSurjective
        (gradedLinearProjection_surjective p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n)))

theorem parabolicInducedGradedCoordinates_projection (n : ℕ) (x : (S n).asGK.V) :
    (parabolicInducedGradedCoordinates p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n
      (linearMap (π n) x) : ((I →₀ ℕ) × (J →₀ ℕ)) →₀ T.V) =
      finsuppDegreeProjection (k := ℂ) δ n (E x.val) := by
  unfold parabolicInducedGradedCoordinates
  rw [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end Coordinates

end ClassicalFPP.RationalInduction
