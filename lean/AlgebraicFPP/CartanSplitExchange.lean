import AlgebraicFPP.CartanRealParabolic
import AlgebraicFPP.CartanOppositeData
import AlgebraicFPP.SplitLineConstituent
import AlgebraicFPP.RegularParameterLine

/-! Standard intertwining operators for the two opposite split gradings. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven

variable (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
  (hq : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))

local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] Y

/-- The ordinary family for the negative grading. The character and
normalized inducing action are transported by the Cartan involution. -/
def splitOpposite (μ : Module.Dual ℂ a) : Representations.{0} P.pairCoordinates :=
  let D := cartanOpposite h N (H) (P.cartan_split_neg Y hy) hq
  let ψ := cartanOppositeCharacter h N (S.character (-μ)) (H) (P.cartan_split_neg Y hy) hq
  (D.parameterFunctor ψ P.preservesBracket).obj Z

/-- The two ordinary modules at the same split parameter, indexed by
the two signs of the grading. -/
def splitOppositePair (μ : Module.Dual ℂ a) :
    Bool → Representations.{0} P.pairCoordinates
  | false => M μ
  | true => N.splitOpposite Z S h Y hy hq μ

/-- The standard intertwining operators between the two parabolics
are regular in both directions off finitely many families of parallel
affine hyperplanes, each family at most countable. -/
def HasRegularExchange : Prop :=
  ∃ (A : AlgebraicKnappSteinFamily (N.splitOppositePair Z S h Y hy hq))
      (n : ℕ) (F : Fin n → Module.Dual ℂ (Module.Dual ℂ a)) (E : Fin n → Set ℂ),
    (∀ i, F i ≠ 0) ∧ (∀ i, (E i).Countable) ∧
    ∀ μ, (∀ i, F i μ ∉ E i) → A.regular μ false true ∧ A.regular μ true false

/-- The identification by evaluation of the twisted
negative-parameter module with the opposite-parabolic term. -/
theorem splitOpposite_iso (μ : Module.Dual ℂ a) :
    Nonempty (twisted h (M (-μ)) ≅ N.splitOpposite Z S h Y hy hq μ) := by
  obtain ⟨e, _⟩ := exists_cartanOpposite_iso h N (S.character (-μ)) Z (H)
    (P.cartan_split_neg Y hy) hq (S.compact_trivial (-μ))
  exact ⟨e⟩

/-- The generic exchange hypothesis implies the comparison along
a line for every prescribed split parameter. -/
theorem regular_cartan_comparison_of_exchange
    (he : N.HasRegularExchange Z S h Y hy hq) :
    N.HasRegularCartanComparison Z S ν h := by
  obtain ⟨A, n, F, E, hn, hc, ha⟩ := he
  obtain ⟨z, hz⟩ := exists_line_infinite_regular F hn E hc ν
    (fun μ ↦ A.regular μ false true ∧ A.regular μ true false) ha
  refine ⟨z, hz.mono ?_⟩
  intro t ht
  let μ := ν + t • z
  change A.regular μ false true ∧ A.regular μ true false at ht
  have e : (M μ) ≅ N.splitOpposite Z S h Y hy hq μ :=
    A.exchangeIso μ false true ht.1 ht.2
  obtain ⟨u⟩ := N.splitOpposite_iso Z S h Y hy hq μ
  have hu : -ν + t • (-z) = -μ := by simp only [μ, neg_add, smul_neg]
  change Nonempty ((M μ) ≅ twisted h (M (-ν + t • (-z))))
  rw [hu]
  exact ⟨e ≪≫ u.symm⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
