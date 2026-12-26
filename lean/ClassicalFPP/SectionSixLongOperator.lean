import ClassicalFPP.SectionSixCentralIntegral
import ClassicalFPP.SectionSixRankOne
import ClassicalFPP.LanglandsImageMultiplicity

/-! The rank identity in the orthogonal deformation. -/

noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
local notation "Ray" => Set.Ici (0 : ℝ)
variable {K T V W : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {J : Ray → Type} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]

/-- Compact matrices of the long operator and the two reorderings.
The intermediate operator is given by its convergent formula, and the
remaining factors by the local normalized intertwiners. -/
structure LongOperator (R : IntegralDatum) (I : Finset (Fin R.f))
    (α : Representation ℂ K R.LargeSpace) (β : Representation ℂ K R.SmallSpace)
    (τ : Representation ℂ K T) (ρ : Representation ℂ K V)
    (ω : Representation ℂ K W) (η : ∀ t, Representation ℂ K (J t)) where
  long : Ray → ρ.IntertwiningMap ω
  image : ∀ t, (long t).range.toRepresentation.Equiv (η t)
  m : ℕ
  n : ℕ
  p : ℕ
  source : Ray → (τ.IntertwiningMap ρ) ≃ₗ[ℂ] (Fin m → ℂ)
  target : Ray → (τ.IntertwiningMap ω) ≃ₗ[ℂ] (Fin p → ℂ)
  internal : Ray → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  external : Ray → (Fin n → ℂ) →ₗ[ℂ] (Fin p → ℂ)
  integral : R.CentralIntegral I internal
  factors : ∀ t, R.MovingFactors I α β τ t.val (external t)
  decomposition : ∀ t, (target t).toLinearMap.comp (IntertwiningMap.llcomp τ ρ ω (long t)) =
    (external t).comp ((internal t).comp (source t).toLinearMap)

namespace LongOperator
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K T} {ρ : Representation ℂ K V}
  {ω : Representation ℂ K W} {η : ∀ t, Representation ℂ K (J t)}
  (L : R.LongOperator I α β τ ρ ω η)

def dimension := finrank ℂ (L.internal ⟨0, by simp⟩).range * finrank ℂ T

theorem constant_dimension [FiniteDimensional ℂ T] [IsIrreducible τ]
    [IsSemisimpleRepresentation ρ] {n : ℕ}
    {S : Subrepresentation (α.tprod (R.columnRepresentation β n))}
    (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation)
    (H : R.Admissible I) (t : Ray) :
    FiniteDimensional ℂ (isotypic τ (η t)) ∧ finrank ℂ (isotypic τ (η t)) = L.dimension := by
  let _ : FiniteDimensional ℂ (τ.IntertwiningMap ρ) := Module.Finite.equiv (L.source t).symm
  exact selected_detecting_dimension_of_sorted_factorization τ (η t)
    (IntertwiningMap.llcomp τ ρ ω (L.long t)) (L.internal ⟨0, by simp⟩)
    (L.external t) (L.source t) (L.target t)
    (selectedImageMultiplicityEquiv τ (L.long t) (L.image t))
    (by rw [L.decomposition, L.integral.constant t])
    ((L.factors t).injective ho H t.property).injOn

end LongOperator

/-- A compact constituent of the column tensor and the factorization
on the multiplicity space of that same constituent. -/
inductive ColumnOperator (R : IntegralDatum) (I : Finset (Fin R.f))
    (τ : Representation ℂ K T) (ρ : Representation ℂ K V)
    (ω : Representation ℂ K W) (η : ∀ t, Representation ℂ K (J t)) : Prop where
  | mk (α : Representation ℂ K R.LargeSpace) (β : Representation ℂ K R.SmallSpace)
      (n : ℕ) (S : Subrepresentation (α.tprod (R.columnRepresentation β n)))
      (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation)
      (L : R.LongOperator I α β τ ρ ω η)

end ClassicalFPP.SectionSix.IntegralDatum
