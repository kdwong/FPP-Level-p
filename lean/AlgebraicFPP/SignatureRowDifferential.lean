import SharedGK.Modules.Basic
import AlgebraicFPP.RationalRowDifferential
import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.OrthogonalPlaneCartan
import ClassicalFPP.SectionSevenDefiningRow
import ClassicalFPP.PairedMatrixRoots
import ClassicalFPP.CartanEigenspaces

/-! Each of the two summands of the defining representation of the compact
orthogonal group is a rational representation of that same group. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

include hθ in
private theorem signature_preserves_colors (t : AlgebraicGroupLieAlgebra ℂ (A))
    (i j : Idx) (h : ((φ) (P.inclusion t)).val i j ≠ 0) : (color) i = (color) j := by
  have hk : P.inclusion t ∈ P.k := by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact P.inclusion.mem_range_self _
  have he : ((φ) (complexificationLieEquiv P.theta (P.inclusion t))).val =
      matrixTheta (color) ((φ) (P.inclusion t)).val := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta (Fin ε) (Fin a) (Fin δ) (Fin b) _
  rw [(cartan_compact_iff_complexTheta_fixed P _).mp hk] at he
  by_contra hn
  exact h ((matrixTheta_eq_self_iff _ _).mp he.symm i j hn)

theorem signature_row_differential (hp : HasSignatureAction P) (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    {I : Type} [Fintype I] [DecidableEq I] (u : I → Idx) (hu : Function.Injective u)
    (hrow : ∀ i j, (color) i = (color) (u j) → i ∈ Set.range u) :
    ∃ c : RationalRepresentation A₀ (I → ℂ),
      ∀ (Y : D.h) (x : I → ℂ) i, P.compactRationalAction c Y x i =
        (dC) (fun j ↦ (basis₀) j Y) (u i) * x i := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨V,_,_,d,b₀,hd⟩ := hp
  obtain ⟨c,hc'⟩ := rational_row_differential hs hc d b₀ (fun t ↦ ((φ) (P.inclusion t)).val)
    hd u hu (fun t i j h ↦ hrow i j (signature_preserves_colors P hθ t i (u j) h))
  refine ⟨c,fun Y ↦ hc' (P.compactTangentEquiv Y.val)
    ((dC) (fun j ↦ (basis₀) j Y)) ?_⟩
  rw [P.compactTangentEquiv_inclusion]
  exact signature_compact_diagonal P hθ D hD Y

end ClassicalFPP.SectionSix
