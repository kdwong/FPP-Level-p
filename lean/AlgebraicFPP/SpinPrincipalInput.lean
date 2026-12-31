import AlgebraicFPP.SpinAngularExchange
import AlgebraicFPP.SpinPositiveSeries

/-! Initial constituent and projected exchange at a regular split
Cartan. The one-dimensional inducing representation is kept fixed. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A} 
  (J₀ : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)

local notation "ξ₀" => pairedCovector J₀ (firstAxes c d) I
local notation "hξ" => pairedCovector_compact J₀ (firstAxes c d) I
local notation "N" => splitInduction P H K hP hreal hp

variable {X : HC.{0} ρP.pair} {x : Fin c → ℝ} {ε δ : ℕ}

variable {allowed : CompactType A → Prop}
open Langlands.LinearAlgebraicGroups
variable (D : PositiveCartan (ℂ ⊗[ℝ] g₀)) (hD : D.positiveElement.val = H)
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
local notation "S₀" => regularSplitData P H K hP hreal hp D hD

/-- The initial subquotient does not depend on the direction of translation. -/
theorem regular_split_origin (Z : Representations.{0} (splitLevi P H))
    (ν ξ : Dual ℂ (splitQuotient (splitLevi P H))) :
    ordinaryRay N Z (splitLine N (S₀) ν ξ) origin =
      ((N).parameterFunctor ((S₀).character ν) P.preservesBracket).obj Z := by
  simp only [ordinaryRay,splitLine,origin,Complex.ofReal_zero,zero_smul,add_zero]

/-- The initial inducing line and the motion of its split character.
The final condition is imposed on the resulting ordinary ray. -/
def FineSpinRay (X : HC.{0} ρP.pair)
    (F : (Ray → Representations.{0} P.pairCoordinates) → Prop) : Prop :=
  ∃ (Z : Representations.{0} (splitLevi P H))
      (ν : Dual ℂ (splitQuotient (splitLevi P H))), finrank ℂ Z.V = 1 ∧
    Representations.IsSubquotient (ABPTV.inCoordinates ρP X)
      (((N).parameterFunctor ((S₀).character ν) P.preservesBracket).obj Z) ∧
    let S := ordinaryRay N Z (splitLine N (S₀) ν (splitFunctional P H ξ₀ hξ))
    F S

theorem FineSpinRay.mono {F G : (Ray → Representations.{0} P.pairCoordinates) → Prop}
    (h : FineSpinRay (I := I) H K hP hreal hp J₀ D hD X F)
    (j : ∀ S, F S → G S) :
    FineSpinRay (I := I) H K hP hreal hp J₀ D hD X G := by
  unfold FineSpinRay at h ⊢
  exact h.imp fun _ hs ↦ hs.imp fun _ ht ↦ ⟨ht.1, ht.2.1, j _ ht.2.2⟩

/-- The ordinary-series inputs on the particular coefficient at the initial
parameter. The angular generators in the exchange condition act on the
given compact types. -/
def SpinPrincipalImages (X : HC.{0} ρP.pair) (μ : CompactType A)
    (ε δ : ℕ) (x y : Fin c → ℝ) (allowed : CompactType A → Prop) : Prop :=
  FineSpinRay (I := I) H K hP hreal hp J₀ D hD X fun S ↦
    OddOpposition (P := P) K x I ε δ X μ S ∧
      SpinPositiveSeries (P := P) K U x y I μ allowed S

theorem ordinaryLineData_of_projected
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hJ : ∀ u, complexificationConjugation g₀ (J₀ (pairedBasis (c+d) c u)).val =
      (J₀ (pairedBasis (c+d) c u)).val)
    (hχ : ∃ C₀ : PositiveCartan (ℂ ⊗[ℝ] g₀),
      C₀.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    (hX : Simple X)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hframe : SpinLineAction (P := P) K J₀ μ allowed)
    (y : Fin c → ℝ) (hH : H = (J₀ (pairedElement (firstAxes c d) (fun i ↦ (y i : ℂ)))).val)
    (hy : ∀ i, 0 < y i) (hi : Function.Injective y) (hord : ∀ i j, x i < x j → y i < y j)
    (h₁ : ∀ τ, allowed τ → HasLineWeights U τ)
    (h₂ : ∀ τ, allowed τ → HasEndWeights U τ)
    (hd : d ≤ 1) (hI : LineMotion d x I)
    (h : SpinPrincipalImages (I := I) H K hP hreal hp J₀ D hD U X μ ε δ x y allowed) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  obtain ⟨Z,ν,hZ,hsub,hop,hs⟩ := h
  have hstd := SpinPositiveSeries.chambers K U hop hs
  have hC := spinLineCriterion_of_centralizer (μ := μ) (allowed := allowed)
    P H K hP hreal hp D hD Z ν (splitFunctional P H ξ₀ hξ) ξ₀ hd hI.nonempty hz
  refine OrdinaryLineData.of_action H K hP hreal hp J₀ Z ν hJ hZ D hD hC hχ hX ?_ ho
    hframe (fun i ↦ (y i : ℂ)) hH hd hI.nonempty (spinRayExchanges_of_angular K U h₁ h₂
      (spinRayExchangeFor_of_chambers K U hI hy hi hord hstd))
  rw [regular_split_origin]
  exact hsub

end ClassicalFPP.SectionSeven
