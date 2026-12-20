import ClassicalFPP.SectionFourTrivialRelativeWallData
import ClassicalFPP.SectionFourTrivialRelativeWallRadical
import ClassicalFPP.OrdinaryHalfDensityFromTrace

noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K" => originalSymplecticCartanPair n
local notation "I" => Fin n ⊕ Fin n
local notation:max "wt" x:arg => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "B" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "P₀" x:arg => lemma47SplitAmbientPair x
local notation:max "P" x:arg => lemma47SplitParabolicPair x
local notation:max "L" x:arg => lemma47SplitLeviPair x

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

variable (x y : Fin n → ℝ) (φ : (B y) →ₐc[ℂ] (B x))
  (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (B x))
  (hxy : ∀ i j : Fin n ⊕ Fin n, wt y i < wt y j → wt x i < wt x j)

local notation "D" => (p x).comap (l y).incl
local notation "wallIncl" => (l y).incl

local notation "inc" => lemma47SplitWallParabolicInclusion x y
local notation "Pᵣ" => lemma47SplitWallParabolicPair x y φ hφ hBx

local notation "Nᵣ" => lemma47SplitWallRelativeData x y φ hφ hBx
local notation "W" => (LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ⊓
  (l y).toSubmodule : Submodule ℂ g)
local notation "J" => (wallIncl).toLinearMap.comp (Nᵣ).radicalEmbedding

include hφ hBx in
/-- In the ambient symplectic Lie algebra the relative radical is the
intersection of the fine radical with the wall Levi. -/
theorem lemma47SplitWallRelativeData_radical_range :
    LinearMap.range J = W := by
  rw [LinearMap.range_comp, (Nᵣ).radical_range, (lemma47SplitRelativeData x).radical_range]
  ext X
  constructor
  · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
    exact ⟨⟨inc Z, hZ, rfl⟩, Z.val.property⟩
  · rintro ⟨⟨Y, hY, rfl⟩, hL⟩
    let Z : D := ⟨⟨Y.val, hL⟩, Y.property⟩
    exact ⟨Z.val, ⟨Z, hY, rfl⟩, rfl⟩

include hφ hBx in
theorem splitWallRelativeRadical_trace (X : D) :
    LinearMap.trace ℂ (Nᵣ).radical.V ((Nᵣ).radical.action X) =
      LinearMap.trace ℂ W
        (lemma47SplitRelativeRadicalAdjoint x y ⟨X.val.val, X.property, X.val.property⟩) := by
  have hrange : LinearMap.range J = W :=
    lemma47SplitWallRelativeData_radical_range x y φ hφ hBx
  have hinj : Function.Injective J :=
    fun _ _ h ↦ (Nᵣ).radical_injective (Subtype.ext h)
  let E : (Nᵣ).radical.V ≃ₗ[ℂ] W :=
    (LinearEquiv.ofInjective J hinj).trans (LinearEquiv.ofEq _ _ hrange)
  have hE (v : (Nᵣ).radical.V) : (E v : g) = J v := rfl
  have h : E.conj ((Nᵣ).radical.action X) =
      lemma47SplitRelativeRadicalAdjoint x y ⟨X.val.val, X.property, X.val.property⟩ := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (E ((Nᵣ).radical.action X (E.symm w)) : g) = ⁅X.val.val, w.val⁆
    rw [hE]
    have he := congrArg (fun z : l y ↦ (z : g)) ((Nᵣ).radical_action X (E.symm w))
    change J ((Nᵣ).radical.action X (E.symm w)) = ⁅X.val.val, J (E.symm w)⁆ at he
    rw [he, ← hE, E.apply_symm_apply]
  exact (LinearMap.trace_conj' ((Nᵣ).radical.action X) E).symm.trans
    (congrArg (LinearMap.trace ℂ W) h)

theorem lemma47Split_halfDensity_tangent_zero (x : Fin n → ℝ)
    (T : AlgebraicGroupLieAlgebra ℂ (B x)) :
    (lemma47SplitNormalizedData x).halfDensity.differential ((P x).inclusion T) = 0 := by
  let M := lemma47SplitNormalizedData x
  have h := M.halfDensity.tangent T
  rw [M.compact_trivial] at h
  change _ = Coalgebra.counit (R := ℂ) (T.val 1) at h
  rw [T.val.map_one_eq_zero, map_zero] at h
  exact h

include hφ hBx hxy in
private theorem splitWallRelativeRadical_tangent_trace_zero
    (T : AlgebraicGroupLieAlgebra ℂ (B x)) :
    LinearMap.trace ℂ (Nᵣ).radical.V ((Nᵣ).radical.action ((Pᵣ).inclusion T)) = 0 := by
    let X := (Pᵣ).inclusion T
    let Xg : (p x ⊓ l y : LieSubalgebra ℂ g) := ⟨X.val.val, X.property, X.val.property⟩
    have hf : inc X = (P x).inclusion T := Subtype.ext (splitWallLevi_tangent x y φ hφ T)
    have ho :
        (⟨X.val.val, lemma47OriginalSplitLevi_le_parabolic n y X.val.property⟩ : p y) =
          (P y).inclusion (coordinateTangentMap φ T) := rfl
    let dx := (lemma47SplitNormalizedData x).halfDensity.differential
    let dy := (lemma47SplitNormalizedData y).halfDensity.differential
    let outer : p y := ⟨X.val.val, lemma47OriginalSplitLevi_le_parabolic n y X.val.property⟩
    let tr := LinearMap.trace ℂ W (lemma47SplitRelativeRadicalAdjoint x y Xg)
    have h : dx (inc X) = dy outer + (1 / 2 : ℂ) * tr :=
      lemma47Split_halfDensity_add_relative x y hxy Xg
    have hfine : dx (inc X) = 0 :=
      (congrArg (fun t : p x ↦ dx t) hf).trans (lemma47Split_halfDensity_tangent_zero x T)
    have houter : dy outer = 0 :=
      (congrArg (fun t : p y ↦ dy t) ho).trans
        (lemma47Split_halfDensity_tangent_zero y (coordinateTangentMap φ T))
    have traceZero {a b z : ℂ} (ha : a = 0) (hb : b = 0) (hz : a = b + (1 / 2 : ℂ) * z) :
        z = 0 := by
      rw [ha, hb, zero_add] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_left (div_ne_zero one_ne_zero two_ne_zero)
    have hw : tr = 0 := traceZero hfine houter h
    exact (splitWallRelativeRadical_trace x y φ hφ hBx X).trans hw

include hφ hBx hxy in
/-- The actual normalized standard induction on the wall Levi, with the
same fine inducing datum as the original normalized standard module. -/
def lemma47SplitWallNormalizedData : OrdinaryInduction.NormalizedData (L y) (L x) :=
  OrdinaryInduction.normalizedDataOfTraceZero Nᵣ (splitWallRelativeRadical_tangent_trace_zero x y φ hφ hBx hxy)

include hφ hBx hxy in
/-- Relative normalization subtracts precisely the outer parabolic
half-density. -/
theorem lemma47SplitWallNormalizedData_halfDensity (X : D) :
    (lemma47SplitWallNormalizedData x y φ hφ hBx hxy).halfDensity.differential X +
      (lemma47SplitNormalizedData y).halfDensity.differential
        ⟨X.val.val, lemma47OriginalSplitLevi_le_parabolic n y X.val.property⟩ =
    (lemma47SplitNormalizedData x).halfDensity.differential (inc X) := by
  let outer := (lemma47SplitNormalizedData y).halfDensity.differential
    (⟨X.val.val, lemma47OriginalSplitLevi_le_parabolic n y X.val.property⟩ : p y)
  let radical := lemma47SplitRelativeRadicalAdjoint x y ⟨X.val.val, X.property, X.val.property⟩
  have hhalf := (lemma47SplitWallNormalizedData x y φ hφ hBx hxy).halfTrace X
  have htrace := splitWallRelativeRadical_trace x y φ hφ hBx X
  have h := hhalf.trans (congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) htrace)
  calc
    _ = ((1 / 2 : ℂ) * LinearMap.trace ℂ W radical) + outer :=
      congrArg (fun z : ℂ ↦ z + outer) h
    _ = outer + (1 / 2 : ℂ) * LinearMap.trace ℂ W radical := add_comm _ _
    _ = _ := (lemma47Split_halfDensity_add_relative x y hxy
      ⟨X.val.val, X.property, X.val.property⟩).symm

include hφ hBx hxy in
/-- The original wall half-density can be evaluated in any linear
coordinates on its relative radical that intertwine the adjoint action. -/
theorem lemma47SplitWall_halfDensity_of_radicalCoordinates
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X : D) (E : V ≃ₗ[ℂ] W) (T : Module.End ℂ V)
    (hT : ∀ v, (E (T v) : g) = ⁅X.val.val, (E v : g)⁆) :
    (lemma47SplitWallNormalizedData x y φ hφ hBx hxy).halfDensity.differential X =
      (1 / 2 : ℂ) * LinearMap.trace ℂ V T := by
  let M := lemma47SplitRelativeRadicalAdjoint x y ⟨X.val.val, X.property, X.val.property⟩
  have h : E.conj T = M := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (E (T (E.symm v)) : g) = ⁅X.val.val, v.val⁆
    exact (hT (E.symm v)).trans
      (congrArg (fun w : W ↦ ⁅X.val.val, w.val⁆) (E.apply_symm_apply v))
  have htrace := (splitWallRelativeRadical_trace x y φ hφ hBx X).trans
    ((congrArg (LinearMap.trace ℂ W) h).symm.trans (LinearMap.trace_conj' T E))
  exact ((lemma47SplitWallNormalizedData x y φ hφ hBx hxy).halfTrace X).trans
    (congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) htrace)

end ClassicalFPP.SectionFour
