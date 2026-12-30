import AlgebraicFPP.SpinWallValues
import AlgebraicFPP.SpinVariationEvaluation

/-! The wall calculation on the original compact intertwining maps,
independently of the chosen multiplicity coordinates. -/

noncomputable section
open LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

open Representation SectionSix Axes Langlands.LinearAlgebraicGroups
set_option quotPrecheck false

namespace OrdinaryVariation
variable {c d : ℕ}
    (V : Grade c → OrdinaryVariation P E)
    (K : ABPTV.CompactRealization A)
    (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (τ : CompactType A)

local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "κ" => K.complexPoints
local notation "δ" => typeAt κ τ

def ValuesInChambers {e : Ray → Fin c → ℝ}
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (e t) a b → B.regular t a b) : Prop :=
  ∀ t a b (h : Forward (e t) a b), Adjacent a b →
    ∀ i j, Crosses a b i j →
      WallValues U τ (e t) i j ((V a).on_type K τ t) ((V b).on_type K τ t)
        (Representations.compactMultiplicityMap κ (δ) (B.operator t a b (reg t a b h)))

theorem on_walls {e : Ray → Fin c → ℝ}
    (hV : ∀ a, Function.Injective (V a).fibre)
    (hs : LineDecomposition U τ) (ht : EndDecomposition U τ)
    (hr : ∀ p q, ∃ p' q', angularGenerator U τ.action p' q' = -angularGenerator U τ.action p q)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (e t) a b → B.regular t a b)
    (hv : ValuesInChambers V K U τ (e := e) B reg)
    (D : CompactCoordinates κ (δ) M) :
    OnWalls U τ (D.operators (e := e) B reg) := by
  intro t a b h ha i j hi
  have hf := factors_of_wall_values U τ (e t) i j _ _ _ hs ht hr
    ((V a).on_type_injective K τ (hV a) t) (hv t a b h ha i j hi) (h i j hi)
  exact .comp (.equiv (D.identify t b))
    (.comp hf (.equiv (D.identify t a).symm))

end OrdinaryVariation
end ClassicalFPP.SectionSeven
