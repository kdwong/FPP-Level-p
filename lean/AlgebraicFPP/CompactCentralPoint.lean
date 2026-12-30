import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.ComplexifiedFixedAlgebra
import ClassicalFPP.SectionSevenTwists

/-! A compact point with adjoint action equal to the Cartan
involution is central in a connected compact algebraic group. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2400
set_option quotPrecheck false

namespace ClassicalFPP

open private ClassicalFPP.RationalComodule.rightTranslate_apply
  ClassicalFPP.RationalComodule.counit_rightTranslate
  from ClassicalFPP.HopfReducednessCharacteristicZero

namespace RationalComodule
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

/-- A point of a connected group whose adjoint action on the Lie
algebra is trivial belongs to the centre. -/
theorem central_of_tangent (hB : AlgebraicPointsSeparate B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (hp : ∀ D, conjugateTangent p D = D)
    (q : WithConv (B →ₐ[ℂ] ℂ)) : p * q = q * p := by
  let c : TauCeti.Comodule ℂ B B := inferInstance
  have h := colinear_of_lieIntertwining_of_connected hB hc (atPoint p.ofConv c) (by
    intro D x
    have he := lieAction_conjugate_atPoint c p D x
    rw [hp D] at he
    exact he.symm)
  have he (k : WithConv (B →ₐ[ℂ] ℂ)) (x : B) :
      Coalgebra.counit (R := ℂ) (atPoint k.ofConv c x) = k.ofConv x := by
    rw [← ClassicalFPP.RationalComodule.rightTranslate_apply]
    exact ClassicalFPP.RationalComodule.counit_rightTranslate _ _
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  rw [← he, ← he, atPoint_convMul, atPoint_convMul]
  exact congrArg (Coalgebra.counit (R := ℂ))
    (atPoint_natural q.ofConv (c := c) (d := c) _ h x).symm

end RationalComodule

namespace SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g}

theorem inner_of_adjoint [P.pairCoordinates.Presentation] (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ e : ℂ ⊗[ℝ] A, e * e = e → e = 0 ∨ e = 1)
    (p : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (h : ∀ x, atPoint p.ofConv P.adjoint x = complexificationLieEquiv P.theta x) :
    Inner P := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_surjective P.compactTangentEquiv.toLinearMap P.compactTangentEquiv.surjective
  refine ⟨p,central_of_tangent hB hc p ?_,h⟩
  intro D
  apply P.injective_inclusion
  have he := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket
    P.adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g)) p D
  have hk : P.inclusion D ∈ complexifiedLieSubalgebra (fixedLieSubalgebra P.theta) := by
    rw [← P.range_eq_fixed]
    exact ⟨D,rfl⟩
  exact he.symm.trans ((h _).trans ((SectionFour.complexified_fixed_iff
    P.theta P.isCartan.1 _).mp hk))

end SectionSeven
end ClassicalFPP
