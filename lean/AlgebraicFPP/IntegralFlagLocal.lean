import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagBijective
import AlgebraicFPP.IntegralFlagInverse
import AlgebraicFPP.IntegralFlagMissingShort

/-! On every admissible ray, restriction of normalized integrals to the
wall factors implies invertibility on all the required compact types. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices

open SectionFour PlaneFlags
open SectionSix.IntegralDatum Langlands.HarishChandra
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    {F : SplitMatrices P R.blockNumber J}
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [ρP : P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]

variable {D : PlaneFlags P M (Fin R.blockNumber → ℂ) R.blockNumber}
    {Z : Representations.{0} M} {k : ℂ}
    (K : ABPTV.CompactRealization A)
    (L : F.BlockIntegrals (R := R) (D.seriesEvaluation Z))
    (hf : FiniteTypeMultiplicities Z.coaction)
    {a : Grade R.blockNumber}
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I
local notation "par" => SignedOrder.line R.exponents (R.movingBlocks I)
local notation "cpt" => K.complexPoints
local notation "M₀" => D.member Z (ν) (ξ)
local notation "V₀" => D.compactPictures Z (ν) (ξ) hf
local notation "W₀" τ:arg => (V₀).coordinates (κ := cpt) (δ := typeAt (cpt) τ)
  (fun b ↦ finite_at_compact_points K _ (D.finite Z (ν) (ξ) hf origin b) τ)
local notation "A₁" => D.onLine Z (ν) (ξ) L.family
local notation "rt" => (L.on_ray (D := D) (Z := Z) I).restrict zero_lt_one
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700


open Representation
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
variable (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
theorem in_columns {τ : CompactType A} (h : columnTypes (R := R) K α ρ τ) :
    InColumns (R := R) α ρ (typeAt (cpt) τ) := by
  obtain ⟨n,S,hS⟩ := h
  let : IsIrreducible (typeAt (cpt) τ) :=
    restriction_irreducible K.complexPoints K.separating τ.action τ.simple
  exact ⟨n,tensor_embedding (R := R) (α := α) (ρ := ρ) S hS⟩

/-- The restriction formula for individual exchanges on ordinary induced modules,
including compact translation and the other inducing coefficients. -/
def BlockIntegrals.Local : Prop :=
  ∀ (y : Fin R.blockNumber → ℝ) a b, Adjacent a b → ∀ i j, Crosses a b i j →
  ∀ h : F.BlockCone (R := R) (R.determinantParameter y) a b,
    Restrictions (R := R) α ρ
      ((pointRepresentation (D.series Z (R.determinantParameter y) a).coaction).comp (cpt))
      (Representations.linearMap (L.op (R.determinantParameter y) a b h))
      (Wall.valueAt (R := R) i j) (Wall.valueAt (R := R) i j y)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
theorem BlockIntegrals.Local.at_character
    (H : L.Local (D := D) (Z := Z) K α ρ)
    (y : Fin R.blockNumber → ℝ) (a b : Grade R.blockNumber) (hab : Adjacent a b)
    (i j : Ix) (hij : Crosses a b i j)
    (η : Dual ℂ (Fin R.blockNumber → ℂ)) (he : R.determinantParameter y = η)
    (h : F.BlockCone (R := R) η a b) :
    Restrictions (R := R) α ρ ((pointRepresentation (D.series Z η a).coaction).comp (cpt))
      (Representations.linearMap (L.op η a b h))
      (Wall.valueAt (R := R) i j) (Wall.valueAt (R := R) i j y) := by
  subst η
  exact H y a b hab i j hij h

theorem BlockIntegrals.ranks_of_local
    (H : L.Local (D := D) (Z := Z) K α ρ)
    (hI : R.Admissible I)
    (h₀ : R.d = 0 → ∀ a b : Grade R.blockNumber, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.BlockCone (R := R) η b a) :
    L.ranks (I := I) (D := D) (Z := Z) K hf α ρ := by
  intro τ hτ
  constructor
  · intro t u v hov ha i j hc W he
    left
    have h := H.at_character K L α ρ ((par) t) u v ha i j hc _ (R.determinant_ray I t)
      ((rt).forward t u v hov)
    have hroot : Wall.valueAt (R := R) i j = (fun z ↦ W.root z) := funext fun z ↦ (he z).symm
    rw [hroot] at h
    have hu : W.threshold < W.root ((par) t) :=
      lt_of_lt_of_eq (W.beyond hI t.property) (W.root_at t.val).symm
    exact (W₀ τ).transition_bijective (t := t) (a := u) (b := v)
      (D.dimensions (τ := τ) Z (ν) (ξ) K (W₀ τ) u v)
      ((A₁).operator t u v ((rt).forward t u v hov)) W (W.root ((par) t)) hu h
      (in_columns (R := R) (τ := τ) K α ρ hτ)
  · intro hd t u v hov ha i j hc he
    exact (W₀ τ).reverse_regular (A₁) (e := par) (rt).forward t u v hov (h₀ hd u v ha i j hc he _)

#print axioms BlockIntegrals.ranks_of_local
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
