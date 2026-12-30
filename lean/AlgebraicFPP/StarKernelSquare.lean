import SharedGK.Modules.Basic
import AlgebraicFPP.StarDoubleWeights
import AlgebraicFPP.CompactPointComparison
import AlgebraicFPP.CompactKernelScalars
import AlgebraicFPP.CompactPointSeparation

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

include hA in
/-- On a connected compact group the differential of the defining
action and the doubled torus imply that its kernel has exponent two. -/
theorem kernel_square (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1)
    (hred : IsLinearlyReductive.{0} (B)) (hD : D.HasKillingNorm)
    (T : CompactTorusMap D C.axes 2)
    (c : TauCeti.Comodule ℂ (B) (V₀))
    (hc : ∀ X, P.compactRationalAction c X = (C.upperBlock X).toLin')
    (p : WithConv ((B) →ₐ[ℂ] ℂ)) (hp : pointRepresentation c p = 1) :
    p ^ 2 = 1 := by
  letI := c
  have hd : Function.Injective (fun t : AlgebraicGroupLieAlgebra ℂ (B) ↦ lieAction (V₀) t) := by
    intro t s he
    obtain ⟨X,rfl⟩ := P.compactTangentEquiv.surjective t
    obtain ⟨Y,rfl⟩ := P.compactTangentEquiv.surjective s
    apply congrArg P.compactTangentEquiv
    apply C.compact_top_injective
    have he' : P.compactRationalAction c X = P.compactRationalAction c Y := he
    rw [hc,hc] at he'
    exact fun i j ↦ congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
      (Matrix.toLin'.injective he')
  have hconj := conjugate_eq_of_point_kernel c hd p hp
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (B)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply point_one_of_compact_types hred
  intro δ v
  obtain ⟨z,hz⟩ := scalar_of_conjugate_eq hA hK p hconj δ.action δ.simple
  obtain ⟨μ,hμ⟩ := D.exists_highestWeight δ
  have hw : D.PointWeight hA p.ofConv μ z := by
    refine ⟨P.compactTypeGKModule hA δ,
      inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ)),?_,
      (P.compactTypeGKModule_highest_iff hA D δ μ).mp hμ⟩
    rw [CartanPair.compactTypeGKModule,P.compactRationalModule_coaction]
    exact hz
  obtain ⟨ν,hν,hν'⟩ := C.doubled_point_weight hA p.ofConv c hp hc hD T δ hμ
  have he := PointWeight.unique D hA hK hD
    (PointWeight.add D hA (PointWeight.add D hA hw hw) hν) hν'
  rw [mul_one] at he
  rw [pow_two,atPoint_convMul,hz,hz,smul_smul,he,one_smul]

end ClassicalFPP.SectionEight.StarCoordinates
