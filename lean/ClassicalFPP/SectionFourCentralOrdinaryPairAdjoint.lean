import ClassicalFPP.SectionFourCentralOrdinaryCompactSubspaces
import ClassicalFPP.ParabolicEnvelopingAction

/-! Bracket and tangent compatibility of the actual central ordinary pairs. -/

noncomputable section

open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => centralOriginalOrdinaryAmbientPair s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "L" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ g :=
  Langlands.RealCoveringGroups.isKilling_complexification

theorem centralOriginalOrdinaryAmbient_preservesBracket :
    EnvelopingCoaction.PreservesBracket (P).adjoint :=
  centralOriginalOrdinaryAdjoint_bracket s hs

theorem centralOriginalOrdinaryLevi_preservesBracket :
    EnvelopingCoaction.PreservesBracket (L).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalOrdinaryAmbient_preservesBracket s hs)
    (G).levi.incl Subtype.val_injective
    (centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform)

theorem centralOriginalOrdinaryParabolic_preservesBracket :
    EnvelopingCoaction.PreservesBracket (Q).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalOrdinaryAmbient_preservesBracket s hs)
    (S).incl Subtype.val_injective
    (centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform)

theorem centralOriginalOrdinaryAmbient_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : g) :
    LinearMap.tensorComponent (tangentFunctional B D) ((P).adjoint.coact x) =
      ⁅(P).inclusion D, x⁆ :=
  ABPTV.compactRestriction_differential («P» := originalSymplecticCartanPair n)
    (centralOriginalOrdinaryCompactPairRestriction s hs) D x

theorem centralOriginalOrdinaryLevi_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : (G).levi) :
    LinearMap.tensorComponent (tangentFunctional B D) ((L).adjoint.coact x) =
      ⁅(L).inclusion D, x⁆ := by
  apply Subtype.val_injective
  letI := (L).adjoint
  letI := (P).adjoint
  let f : TauCeti.Comodule.Hom ℂ B (G).levi g :=
    ⟨(G).levi.incl.toLinearMap,
      centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform⟩
  have he := differential_natural D f x
  have hx := centralOriginalOrdinaryAmbient_adjoint_differential s hs D (x : g)
  have hinc := DFunLike.congr_fun
    (centralOriginalOrdinaryLeviPair_inclusion s hs hpos μ hμ hlen hform) D
  exact he.symm.trans (hx.trans
    ((congrArg (fun y : g ↦ ⁅y, (x : g)⁆) hinc).symm.trans
      (LieHom.map_lie (G).levi.incl _ _).symm))

theorem centralOriginalOrdinaryParabolic_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : S) :
    LinearMap.tensorComponent (tangentFunctional B D) ((Q).adjoint.coact x) =
      ⁅(Q).inclusion D, x⁆ := by
  apply Subtype.val_injective
  letI := (Q).adjoint
  letI := (P).adjoint
  let f : TauCeti.Comodule.Hom ℂ B S g :=
    ⟨(S).incl.toLinearMap,
      centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform⟩
  have he := differential_natural D f x
  have hx := centralOriginalOrdinaryAmbient_adjoint_differential s hs D (x : g)
  have hinc := DFunLike.congr_fun
    (centralOriginalOrdinaryParabolicPair_inclusion s hs hpos μ hμ hlen hform) D
  exact he.symm.trans (hx.trans
    ((congrArg (fun y : g ↦ ⁅y, (x : g)⁆) hinc).symm.trans
      (LieHom.map_lie (S).incl _ _).symm))

end ClassicalFPP.SectionFour
