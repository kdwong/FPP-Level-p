import ClassicalFPP.SectionFourTrivialTwoLineWallConstituent
import ClassicalFPP.SectionFourTrivialActualTwoLineRotation

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv CategoryTheory
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

namespace ClassicalFPP.SectionFour

variable {r : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "I" => Fin (r + 1)
local notation "C" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "V" τ => (Fin (τ).dim → ℂ)
local notation "D₀" => matrixDiagonalLie (r + 1)

attribute [local instance] LieRing.ofAssociativeRing lemma47_matrixDiagonal_nilpotent
private local instance (τ : CompactType C) : LieRingModule (Matrix I I ℂ) (V τ) :=
  LieRingModule.compLieHom (V τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix I I ℂ) (V τ) :=
  LieModule.compLieHom (V τ) (originalCompactMatrixAction (r + 1) τ.action)

private theorem twoLineRotation_reversed {U : Type} [AddCommGroup U] [Module ℂ U]
    (M : Module.End ℂ U) (L : Submodule ℂ U) (p : ℤ) (hp : p = 0 ∨ p = 1)
    (h : L ≤ ⨆ q : {q : ℤ // q ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})},
      L ⊓ M.eigenspace (q.val : ℂ)) :
    L ≤ ⨆ q : {q : ℤ // q ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})},
      L ⊓ (-M).eigenspace (q.val : ℂ) := by
  refine h.trans (iSup_le fun q ↦ ?_)
  have hq : -q.val ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1}) := by
    let admissible : Set ℤ := if p = 0 then {-2, 0, 2} else {-1, 1}
    suffices hs : ∀ a ∈ admissible, -a ∈ admissible from hs q.val q.property
    intro a ha
    rcases hp with rfl | rfl
    · simp only [admissible, if_pos rfl, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      omega
    · simp only [admissible, if_neg (show (1 : ℤ) ≠ 0 by decide),
        Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      omega
  refine le_iSup_of_le ⟨-q.val, hq⟩ ?_
  intro v hv
  refine ⟨hv.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
  have hMv := Module.End.mem_eigenspace_iff.mp hv.2
  change (-M) v = ((-q.val : ℤ) : ℂ) • v
  rw [LinearMap.neg_apply, hMv, Int.cast_neg, neg_smul]

open RealPlane in
/-- A contributing two-line atom survives the local normalized operator.
The order on weights used for the highest weight and the order of the
signed parabolic axes may differ. Both give the same allowed set of
rotation weights. -/
theorem twoLineWall_nonzero_of_ordered_row
    (y : I → ℝ) (τ : CompactType C) (label : I → G) (a : G) (ord : I → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (U : Subrepresentation (matrixBlockPointRepresentation label τ.action)) (hU : IsAtom U)
    (g : Fin 2 ≃ {i : I // label i = a}) (hg : StrictMono (fun j ↦ ord (g j).val))
    (μ : I → ℤ) (u : U.toSubmodule) (hu : (u : V τ) ≠ 0)
    (hμ : (u : V τ) ∈ weightSpace (V τ)
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ)) : D₀ → ℂ))
    (hupper : ∀ i j, label i = label j → ord i < ord j →
      (originalCompactMatrixAction (r + 1) τ.action) (Matrix.single i j (1 : ℂ)) u = 0)
    (hspan : (⨆ β : I → ℤ, weightSpace (V τ)
      (matrixRowWeight (r + 1) (fun i ↦ (β i : ℂ)) : D₀ → ℂ)) = ⊤)
    {K : Type} [Fintype K] [DecidableEq K] (e : Fin 2 ⊕ K ≃ I) (s : I → Bool)
    (horder :
      (e (.inl 0) = (g 0).val ∧ e (.inl 1) = (g 1).val) ∨
      (e (.inl 0) = (g 1).val ∧ e (.inl 1) = (g 0).val))
    (hc : let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
      w (exchangeSignedAxes s (.inl (e (.inl 0)))) =
        w (exchangeSignedAxes s (.inl (e (.inl 1)))))
    (A ε p : ℤ) (hp : p = 0 ∨ p = 1)
    (hrow : TrivialLineWallRowBounds A ε (2 * A - 2 + p) (fun j ↦ μ (g j).val))
    (X Y : Representations (lemma47SplitLeviPair y))
    {D : Type} [AddCommGroup D] [Module ℂ D]
    (ev : X.V →ₗ[ℂ] D) (ev' : Y.V →ₗ[ℂ] D)
    (j : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐ[ℂ] ℂ) →* matrixBlockPoints label)
    (Q : Matrix.GeneralLinearGroup I ℂ)
    (hQ : Q.val ∈ matrixBlockLie label) (hQ' : (Q⁻¹).val ∈ matrixBlockLie label)
    (F : Representation.Equiv ((matrixBlockPointRepresentation label τ.action).comp j)
      ((pointRepresentation τ.action).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y))))
    (hF : ∀ u, F u = atPoint (lemma47NativePointOfMatrix (r + 1) Q).ofConv τ.action u)
    (f : Representation.IntertwiningMap ((matrixBlockPointRepresentation label τ.action).comp j)
      (pointRepresentation X.coaction))
    (T : X ⟶ Y) (z : ℂ) (hz : 1 < z.re)
    (hpar : ∀ Z : planeLie, Z.val 1 0 = 0 →
      ev.comp ((X.action.comp (lemma47TwoLineWallLie e s y hc)) Z) = ((z + 1) * Z.val 0 0) • ev)
    (hnorm : ∀ v, X.action (lemma47TwoLineWallLie e s y hc planeH) v = (p : ℂ) • v →
      ev' (Representations.linearMap T v) = ev v)
    (hdetect : ∃ v ∈ U.toSubmodule, ev (f v) ≠ 0) :
    ∃ v ∈ U.toSubmodule, Representations.linearMap T (f v) ≠ 0 := by
  have hweights := twoLineWall_rotation_le_constituent_weightSpaces τ label a ord hord U hU
    g hg μ u hu hμ hupper hspan A ε p hp hrow
  have hweights' :
      let i := e (.inl 0)
      let j := e (.inl 1)
      let M := Complex.I • (Matrix.single j i (1 : ℂ) - Matrix.single i j 1)
      U.toSubmodule ≤
        ⨆ q : {q : ℤ // q ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})},
          U.toSubmodule ⊓ (originalCompactMatrixAction (r + 1) τ.action M).eigenspace (q.val : ℂ) := by
    dsimp only
    rcases horder with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, h₁, map_smul]
      exact hweights
    · rw [h₀, h₁, ← neg_sub, smul_neg, map_neg, map_smul]
      exact twoLineRotation_reversed _ U.toSubmodule p hp hweights
  exact twoLineWall_nonzero_on_compact_summand y τ label U X Y ev ev' j Q hQ hQ' F hF f e s hc
    p hp hweights' T z
    (fun h ↦ by norm_num [h] at hz)
    (fun h ↦ by norm_num [h] at hz) hpar hnorm hdetect

end ClassicalFPP.SectionFour
