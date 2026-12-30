import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointFrames
import AlgebraicFPP.IntegrationByMinors

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open RationalComodule Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

open private ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines
  from AlgebraicFPP.IntegrationByMinors

open ABPTV.InvariantDifferentials
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The sum of the weights in a Borel-stable coordinate subspace is
realized in an exterior power trivial at the specified point. -/
theorem PointWeight.of_minor (p : (B) →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ (B) (J → ℂ))
    (hp : atPoint p c = LinearMap.id) (i : I ↪ J)
    (M : P.k → Matrix J J ℂ) (hM : ∀ X, P.compactRationalAction c X = (M X).toLin')
    (μ : Λ)
    (ht : ∀ t : D.h, ∀ a ∉ Set.range i, ∀ b, M t.val a (i b) = 0)
    (hn : ∀ x : 𝔫, ∀ a ∉ Set.range i, ∀ b, M x.val a (i b) = 0)
    (hμ : ∀ t : D.h, ∑ b, M t.val (i b) (i b) = μ t)
    (hz : ∀ x : 𝔫, ∀ b, M x.val (i b) (i b) = 0) :
    D.PointWeight hA p μ 1 := by
  have hi : Function.Injective (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns i) := by
    intro v w e
    funext a
    exact (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at i v a).symm.trans ((congrFun e _).trans (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at i w a))
  apply PointWeight.of_frame D hA p c hp μ (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns i) hi
    (fun t ↦ ((M t.val).submatrix i i).toLin') (fun x ↦ ((M x.val).submatrix i i).toLin')
  · intro t v
    rw [hM]
    exact ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines i _ (ht t) v
  · intro x v
    rw [hM]
    exact ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines i _ (hn x) v
  · intro t
    rw [Matrix.trace_toLin'_eq]
    exact hμ t
  · intro x
    rw [Matrix.trace_toLin'_eq]
    exact Finset.sum_eq_zero fun b _ ↦ hz x b

end ClassicalFPP.CompactWeightData
