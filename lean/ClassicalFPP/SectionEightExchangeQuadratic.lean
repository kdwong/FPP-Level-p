import ClassicalFPP.MatrixLeviProjection
import ClassicalFPP.SectionEightSplitSpectrum
import ClassicalFPP.SectionEightActiveOrbit

/-! The projected quadratic relation needed in the polar integral. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
variable (hS : (atPoint p P.adjoint) (C.splitAxis hd a + C.splitAxis hd b) =
    C.splitAxis hd a + C.splitAxis hd b)
  (hT : (atPoint p P.adjoint) ((C.splitCoroot hd a).val.val + (C.splitCoroot hd b).val.val) =
    (C.splitCoroot hd a).val.val + (C.splitCoroot hd b).val.val)
local notation "π" => C.project (F)
local notation "L" => C.defining
local notation "X" => π (σ (H))

include hS in
theorem orbit_bracket_zero (Y : 𝔤) : π (σ ⁅A₀,Y⁆) = 0 := by
  rw [atPoint_lie p P.adjoint P.preservesBracket,hS,C.project_apply,LieHom.map_lie,
    C.defining_axis_sum hd a b hab,Ring.lie_def,(F).project_commutator rfl,(F).project_axis,
    Matrix.one_mul,Matrix.mul_one,sub_self]

include hS in
theorem orbit_bracket (Y : 𝔤) :
    π (σ ⁅H,Y⁆) = X * π (σ Y) - π (σ Y) * X := by
  rw [atPoint_lie p P.adjoint P.preservesBracket,C.project_apply,LieHom.map_lie,
    Ring.lie_def,(F).project_commutator (C.orbit_commutes hd a b hab p hS)]
  rfl

include hS in
/-- The projection of the transported parabolic is contained in the
nonnegative eigenspaces for the transported difference. -/
theorem orbit_quadratic (hlt : a < b) (Y : 𝔤) (hy : Y ∈ C.splitParabolic hd) :
    let Z := π (σ Y)
    X * (X * Z - Z * X) - (X * Z - Z * X) * X = (X * Z - Z * X) + (X * Z - Z * X) := by
  have he := (C.split_grading hd).quadratic (C.pair_grading hd a b) (C.difference_grading hd a b)
    C.defining_injective (difference_values a b hlt) ((π).comp (atPoint p P.adjoint))
    (C.orbit_bracket_zero hd a b hab p hS) Y hy
  simp only [LinearMap.comp_apply,C.orbit_bracket hd a b hab p hS,two_smul] at he
  exact he

end ClassicalFPP.SectionEight.StarCoordinates
