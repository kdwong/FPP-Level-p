import AlgebraicFPP.UnitaryGenerationByExtremal
import AlgebraicFPP.GradedScalarEvaluation
import AlgebraicFPP.UnitaryCompactHighestLine
import AlgebraicFPP.UnitaryAxisCoefficient

/-! A coefficient in the initial grade attached to a compact copy. -/
noncomputable section
open TauCeti.Comodule CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 5210
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]
open UnitaryPieri RationalCoinduction
local notation "Res" => P.compactRestrictionFunctor
open Polynomial
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))
local notation "Kᶜ" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
variable (Z : Representations.{0} Q.leviPair)
local notation "W" => Q.inflateBlock.obj Z
local notation "Y" => Q.stage.coinduction.obj (W)

/-- There is a single highest coefficient for testing all the
weighted polynomials attached to the specified interval. -/
theorem initial_scalar (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    {r : Bool} {a b : Fin d.length} (hab : a ≤ b) (hgap : d.IntervalParameter a b r) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    let t := ∑ i, d.lowestWeight.matrixEntry i * (blockHeight d i : ℂ)
    ∀ f : HomK τ (Q.induceBlock Z), f ≠ 0 →
      ∃ H : Kᶜ, C.compactMatrixMap H = heightMatrix d ∧
      ∃ x, C.HighestLine τ d.lowestWeight x ∧
      ∃ φ, HighestGrade.IsDual (typeLie τ H) t x φ ∧
      ∃ v : (Y).V, Q.stage.ScalarEvaluation (Y) d.inductionDegree τ f (φ.smulRight v) ∧
      ∀ w : Fin d.length → Fin d.length → ℝ, (∀ i j, 0 ≤ w i j) →
        (∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b) → 0 < w a a →
        ∃ P' : ℝ[X], ∀ z : ℂ, UniversalEnvelopingAlgebra.lift ℂ (Y).action
          (-weightedProduct C d r w P') v = z • v → z.re < 0 := by
  intro τ t f hf
  have hW := Q.inflateBlock_spec Z
  obtain ⟨L,hL,hs⟩ := Q.inflated_height Z W (Q.principal_height hd Z hZ) hW
  let R₀ := Q.compactRestriction
  letI := τ.action
  letI := corestrictRationalComodule R₀.coordinate.toCoalgHom τ.action
  have hm (T : AlgebraicGroupLieAlgebra ℂ B) :
      C.compactMatrixMap (R₀.tangent T) = C.lie (Q.ambientPair.inclusion T) :=
    congrArg C.lie (DFunLike.congr_fun R₀.inclusion_eq T).symm
  have hH := (hm L.tangent).trans hL
  obtain ⟨x,hx⟩ := highest_line hc hd.2.2.2.2.2.2
  have hg : HighestGrade (RationalComodule.lieAction (B := B) (Vᶜ τ) L.tangent) t x := by
    rw [R₀.restricted_action τ.action L.tangent]
    exact hx.height hd _ hH
  obtain ⟨u,hu,_,he⟩ := Q.exterior_grade d.inductionDegree L.tangent hL
  let b₀ := fun i ↦ (blockHeight d i : ℂ)
  have hprev (i : ℕ) (hi : i+1 = d.inductionDegree) :
      HighestGrade (LieCochain.exteriorAction (Q.stage.compactGrade L.tangent) i)
        (d.compactSum b₀) 0 := by
    obtain ⟨u',hu',h₀,_⟩ := Q.exterior_grade i L.tangent hL
    rw [h₀ (by omega)] at hu'
    exact hu'
  obtain ⟨v,hv,hn,hT,hD,φ,hφ,heval⟩ := L.graded_scalar_evaluation W
    d.inductionDegree τ _ _ t hs (d.lowest_diagonal_identity hd b₀)
      (Q.height_tangent_central L.tangent hL) hu hprev hg f hf
  rw [R₀.restricted_action τ.action L.tangent] at hφ
  refine ⟨_,hH,x,hx,φ,hφ,v,heval,?_⟩
  intro w hw hsupp hp
  obtain ⟨e,he',_⟩ := hW
  refine Q.negative_coefficient Z W e he' L hL _ hs hd hZ v hv hn hT ?_
    hab hgap w hw hsupp hp
  intro T c ht
  rw [← d.lowest_diagonal_identity hd c]
  apply hD T _ _ (he T c ht)
  rw [R₀.restricted_action τ.action T]
  exact hx.diagonal _ _ ((hm T).trans ht)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
