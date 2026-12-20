import ClassicalFPP.SectionFourCentralRadicalFiberCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryCommonPlane
import ClassicalFPP.TensorColinearFactor

/-! The actual nilradical coordinates intertwine the full rational
action of the common compact Cartan. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "A" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "F" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform

private local instance : Module.Free ℂ T := Module.Free.of_divisionRing ℂ T
private local instance : Module.Flat ℂ T := Module.Flat.of_free

theorem centralOriginalRadicalFiberCoordinates_coaction :
    ((F).rTensor T).comp (N).radical.coact =
      (corestrictRationalComodule (r).toCoalgHom (P).adjoint).coact.comp (F) := by
  let e := (E).toLinearMap
  have he : Function.Injective e := (E).injective
  have hEF : e.comp (F) = (N).radicalEmbedding := by
    apply LinearMap.ext
    intro v
    exact centralOriginalRadicalFiberCoordinates_embedding s hs hpos mu hmu hlen hform v
  have hE : (e.rTensor T).comp
        (corestrictRationalComodule (r).toCoalgHom (P).adjoint).coact =
      (corestrictRationalComodule (r).toCoalgHom (A).adjoint).coact.comp e := by
    letI := (A).adjoint
    letI := (P).adjoint
    letI := corestrictRationalComodule (r).toCoalgHom (A).adjoint
    letI := corestrictRationalComodule (r).toCoalgHom (P).adjoint
    exact (corestrictHom (r).toCoalgHom
      (transportHom (A).adjoint (E).toLinearEquiv)).map_coact
  have hn : ((N).radicalEmbedding.rTensor T).comp (N).radical.coact =
      (corestrictRationalComodule (r).toCoalgHom (A).adjoint).coact.comp
        (N).radicalEmbedding := (N).radical_adjoint
  exact rTensor_colinear_of_injective_factor e he (F) (N).radicalEmbedding
    (N).radical.coact _ _ hEF hE hn

end ClassicalFPP.SectionFour
