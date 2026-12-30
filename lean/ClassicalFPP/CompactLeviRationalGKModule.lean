import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.CompactLeviTangentPair

/-! Differentiation of a rational compact Levi representation in its
full tangent algebraic pair. -/

noncomputable section

open LieAlgebra TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hB : AlgebraicPointsSeparate B)
  (hinj : Function.Injective Q.ambientPair.inclusion)

include hinj in
theorem compactLeviTangentPair_injective :
    Function.Injective (Q.compactLeviTangentPair hC hB).inclusion := by
  intro D E h
  apply hinj
  have h₁ := DFunLike.congr_fun (Q.compactLeviTangentPair_inclusion hC hB) D
  have h₂ := DFunLike.congr_fun (Q.compactLeviTangentPair_inclusion hC hB) E
  have h₃ := DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D
  have h₄ := DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) E
  calc
    Q.ambientPair.inclusion D =
      P.k.incl ((Q.compactLieAtLeviGroup hC).inclusion D) := h₃.symm
    _ = P.k.incl ((Q.compactLeviTangent hC).incl
      ((Q.compactLeviTangentPair hC hB).inclusion D)) := congrArg _ h₁.symm
    _ = P.k.incl ((Q.compactLeviTangent hC).incl
      ((Q.compactLeviTangentPair hC hB).inclusion E)) := by rw [h]
    _ = P.k.incl ((Q.compactLieAtLeviGroup hC).inclusion E) := congrArg _ h₂
    _ = Q.ambientPair.inclusion E := h₄

theorem compactLeviTangentPair_inclusion_conjugateTangent
    (p : WithConv (B →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ B) :
    atPoint p.ofConv (Q.compactLeviTangentPair hC hB).adjoint
        ((Q.compactLeviTangentPair hC hB).inclusion D) =
      (Q.compactLeviTangentPair hC hB).inclusion (conjugateTangent p D) := by
  have hcompact := Q.ambientPair.subpair_inclusion_conjugateTangent
    P.k.incl Subtype.val_injective
    (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)
    (Q.ambientPair.inclusion_conjugateTangent
      Q.ambient_preservesBracket Q.ambient_adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g₀)))
  exact (Q.compactLieAtLeviGroup hC).subpair_inclusion_conjugateTangent
    (Q.compactLeviTangent hC).incl Subtype.val_injective
    (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLeviTangentPair_adjoint hC hB) hcompact p D

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B V)

/-- A rational compact Levi representation on its original vector space,
with Lie action obtained by differentiating the same rational coaction. -/
def compactLeviRationalModule :
    Representations.{v} (Q.compactLeviTangentPair hC hB) :=
  (Q.compactLeviTangentPair hC hB).fullTangentRationalModule
    ⟨Q.compactLeviTangentPair_injective hC hB hinj,
      Q.compactLeviTangentPair_full hC hB⟩
    hB (Q.compactLeviTangentPair_inclusion_conjugateTangent hC hB) c

end ClassicalFPP.ProperThetaStableParabolic
