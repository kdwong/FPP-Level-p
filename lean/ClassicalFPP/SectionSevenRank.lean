import ClassicalFPP.SectionSevenProducts
import ClassicalFPP.SelectedDetectingDimension

/-! Rank of the long operator on the detecting multiplicity space. -/

noncomputable section
open Representation Module
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {K F J M N : Type} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The long intertwining map in dominant order. The maps R and S
reorder the compact multiplicity spaces for its factorization through
the fixed intermediate map B. Their reverse maps are retained. -/
structure LongOperator (τ : Representation ℂ K F) (η : Representation ℂ K J)
    (B : M →ₗ[ℂ] N) (active sorting : Branches) where
  V : Type
  [addV : AddCommGroup V]
  [spaceV : Module ℂ V]
  W : Type
  [addW : AddCommGroup W]
  [spaceW : Module ℂ W]
  L : Type
  [addL : AddCommGroup L]
  [spaceL : Module ℂ L]
  ρ : Representation ℂ K V
  σ : Representation ℂ K W
  [semisimple : IsSemisimpleRepresentation ρ]
  A : ρ.IntertwiningMap σ
  image : A.range.toRepresentation.Equiv η
  R : τ.IntertwiningMap ρ →ₗ[ℂ] M
  R' : M →ₗ[ℂ] τ.IntertwiningMap ρ
  source : Sorting sorting R R'
  S : τ.IntertwiningMap σ →ₗ[ℂ] L
  S' : L →ₗ[ℂ] τ.IntertwiningMap σ
  target : Sorting sorting S S'
  C : N →ₗ[ℂ] L
  complementary : Factors active C
  factorization : S.comp (IntertwiningMap.llcomp τ ρ σ A) = C.comp (B.comp R)

attribute [instance] LongOperator.addV LongOperator.spaceV LongOperator.addW
  LongOperator.spaceW LongOperator.addL LongOperator.spaceL LongOperator.semisimple

theorem LongOperator.dimension [FiniteDimensional ℂ F] [FiniteDimensional ℂ M]
    {τ : Representation ℂ K F} [IsIrreducible τ] {η : Representation ℂ K J}
    {B : M →ₗ[ℂ] N} {active sorting : Branches}
    (T : LongOperator τ η B active sorting)
    (ha : ∀ D u, active D u → D.Regular u)
    (hs : ∀ D u, sorting D u → D.Normalized) :
    FiniteDimensional ℂ (isotypic τ η) ∧
      finrank ℂ (isotypic τ η) = finrank ℂ B.range * finrank ℂ F := by
  let R := T.source.equivalence hs
  let S := T.target.equivalence hs
  let : FiniteDimensional ℂ (τ.IntertwiningMap T.ρ) := Module.Finite.equiv R.symm
  exact selected_detecting_dimension_of_sorted_factorization τ η
    (IntertwiningMap.llcomp τ T.ρ T.σ T.A) B T.C R S
    (selectedImageMultiplicityEquiv τ T.A T.image) T.factorization
    (T.complementary.injective ha).injOn

abbrev Ray := Set.Ici (0 : ℝ)
def origin : Ray := ⟨0, le_refl (0 : ℝ)⟩

/-- The compact operator on the intermediate Levi is fixed throughout
the deformation. The orders used for the image theorem can change. -/
structure Factorization (τ : Representation ℂ K F) {Y : Ray → Type}
    [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]
    (η : ∀ t, Representation ℂ K (Y t)) (active sorting : ℝ → Branches) where
  source : Type
  [addM : AddCommGroup source]
  [spaceM : Module ℂ source]
  [finiteM : FiniteDimensional ℂ source]
  middle : Type
  [addN : AddCommGroup middle]
  [spaceN : Module ℂ middle]
  B : source →ₗ[ℂ] middle
  operator : ∀ t : Ray, LongOperator τ (η t) B (active t.val) (sorting t.val)

attribute [instance] Factorization.addM Factorization.spaceM Factorization.finiteM
  Factorization.addN Factorization.spaceN

theorem Factorization.dimension [FiniteDimensional ℂ F]
    {τ : Representation ℂ K F} [IsIrreducible τ] {Y : Ray → Type}
    [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]
    {η : ∀ t, Representation ℂ K (Y t)} {active sorting : ℝ → Branches}
    (T : Factorization τ η active sorting)
    (ha : ∀ v, 0 ≤ v → ∀ D u, active v D u → D.Regular u)
    (hs : ∀ v, 0 ≤ v → ∀ D u, sorting v D u → D.Normalized) (t : Ray) :
    FiniteDimensional ℂ (isotypic τ (η t)) ∧
      finrank ℂ (isotypic τ (η t)) = finrank ℂ T.B.range * finrank ℂ F :=
  (T.operator t).dimension (ha _ t.property) (hs _ t.property)

end ClassicalFPP.SectionSeven
