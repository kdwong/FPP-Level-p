import ClassicalFPP.SectionEightExchangeCharacter
import ClassicalFPP.SectionEightWallStabilizer

/-! Normalized integration over the compact stabilizer of an exchange wall. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)

variable (hd : n = 2*(r+1)+δ)
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups CompactHecke
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}
open SectionNine
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
  {X : HC.{0} R.pair} (c : CharacterCoefficient R X)
  (hm : ∀ k ∈ stabilizerGroup P (C.splitElement hd) R, ∀ v,
    c.value (X.obj.compactAction k v) = c.character k * c.value v)
  (t : ℝ)
  (hc : ∀ Y : P.k, X.obj.lieAction Y.val c.vector =
    C.determinantTrace (t:ℂ) Y.val • c.vector)
  (x : Fin (r+1) → ℝ)
  (he : ∀ (U : C.splitParabolic hd) v, c.value (X.obj.lieAction U.val v) =
    (splitExponent δ x (C.axial hd U.val) + C.residualTrace hd (t:ℂ) U.val) * c.value v)
local notation "S" => C.splitElement hd
local notation "M" => stabilizerGroup P S R
local notation "q" => C.splitParabolic hd
local notation "I" => Fin (r+1)

include hA hK K hP hr hm hc he

theorem exchange_functional (i : Fin r) (hx : x i.succ < x i.castSucc) :
    c.HasBlockFunctional M (q)
      (fun Z ↦ splitExponent δ (x ∘ adjacent i) (C.axial hd Z.val) +
        C.residualTrace hd (t:ℂ) Z.val)
      (stabilizerImage P (C.blockElement hd (exchangeHeight i)) R) := by
  let H := C.blockElement hd (exchangeHeight i)
  let u := rationalStabilizerRestriction P.adjoint H
  let κ := stabilizerImage P H R
  have hfix : ∀ p, R.pair.adjoint (κ p) H = H := fun p ↦ stabilizerImage_mem P H R p
  obtain ⟨Λ,h1,hΛ,hR⟩ := K.stabilizer_integral hP H (C.real_block hd hr _)
  let F := Active.pairFrame hd i.castSucc i.succ Fin.castSucc_lt_succ.ne
  obtain ⟨d,hd'⟩ := stabilizer_tangent_family P H (fun j ↦ (C.rotation F j).val)
    (fun j ↦ (C.rotation F j).property) (C.exchange_rotation hd i)
  refine C.exchange_character hd i hA hK (stabilizer_separates P H) u κ
    (stabilizerImage_eval P H R) hfix d hd' c (t:ℂ) hm ?_
    (C.stabilizer_lift hd hA hK (exchangeHeight i)) Λ h1 hΛ hR hc x hx he
  intro k hk
  rw [map_sub,C.stabilizer_axis hd hA hK k hk,C.stabilizer_axis hd hA hK k hk]

end ClassicalFPP.SectionEight.StarCoordinates
