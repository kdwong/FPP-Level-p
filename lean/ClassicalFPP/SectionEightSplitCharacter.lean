import ClassicalFPP.TrivialCompactDifferential
import ClassicalFPP.SectionEightSplitDifferential
import ClassicalFPP.SectionEightPlaneStabilizer
import ClassicalFPP.CartanTraceInvariant
import ClassicalFPP.SectionFourRelativeNormalizedInduction

/-! Split characters of the actual algebraic parabolic pair. -/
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
open DualTraceFamilies RationalComodule
variable (x : Fin r → ℂ)
local notation "Hₓ" => direction (C.axialDirection hd) x

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)

include hA hK in
theorem direction_fixed (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (h : atPoint p P.adjoint (C.splitElement hd) = C.splitElement hd) :
    atPoint p P.adjoint Hₓ = Hₓ := by
  rw [direction,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := C.point_fixes_planes hd hA hK p h i
  rw [map_smul,axialDirection,map_smul,splitAxis,map_add,hi.1,hi.2]

include hA hK in
theorem direction_invariant (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (h : atPoint p P.adjoint (C.splitElement hd) = C.splitElement hd) (Y : 𝔤) :
    tracePair C.defining Hₓ (atPoint p P.adjoint Y) = tracePair C.defining Hₓ Y := by
  have ht := P.trace_invariant hA hK C.defining p Hₓ Y
  rw [C.direction_fixed hd x hA hK p h] at ht
  exact ht

variable {B l I : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : SectionFour.RelativeNormalizedInductionData P.pairCoordinates L)
  (hp : N.parabolic = C.splitParabolic hd)
  (p : I → B →ₐ[ℂ] ℂ) (hs : SeparatingPointFamily p)
  (hfix : ∀ i, atPoint ((p i).comp N.compact.coordinate.toAlgHom) P.adjoint
     (C.splitElement hd) = C.splitElement hd)

include hA hK hfix in
theorem splitDifferential_invariant (i : I) (Y : N.parabolic) :
    C.splitDifferential hd x hp (atPoint (p i) N.parabolicPair.adjoint Y) =
    C.splitDifferential hd x hp Y := by
  have he : (atPoint (p i) N.parabolicPair.adjoint Y).val =
      atPoint (p i) N.ambientPair.adjoint Y.val :=
    (atPoint_natural (p i) N.parabolic.incl.toLinearMap N.parabolic_adjoint Y).symm
  rw [C.splitDifferential_apply,C.splitDifferential_apply,he,N.compact.adjoint_at_point]
  exact C.direction_invariant hd x hA hK _ (hfix i) Y.val

theorem splitDifferential_tangent (d : AlgebraicGroupLieAlgebra ℂ B) :
    C.splitDifferential hd x hp (N.parabolicPair.inclusion d) = 0 := by
  have he : (N.parabolicPair.inclusion d).val = N.ambientPair.inclusion d :=
    DFunLike.congr_fun N.parabolic_inclusion d
  have hk : N.ambientPair.inclusion d ∈ P.k := by
    have hr : P.inclusion.range = P.k := P.range_eq_fixed
    rw [← hr]
    exact ⟨N.compact.tangent d,(DFunLike.congr_fun N.compact.inclusion_eq d).symm⟩
  rw [C.splitDifferential_apply,he]
  exact C.direction_compact hd x ⟨_,hk⟩

/-- The compact character is trivial on the entire stabilizer,
including its components. The infinitesimal exponent is $2x_i$ on
the axis of the $i$th orthogonal plane. -/
def splitCharacter (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hp : N.parabolic = C.splitParabolic hd) (hs : SeparatingPointFamily p)
    (hfix : ∀ i, atPoint ((p i).comp N.compact.coordinate.toAlgHom) P.adjoint
     (C.splitElement hd) = C.splitElement hd) : PairCharacter N.parabolicPair :=
  PairCharacter.ofTrivialCompact N.parabolicPair p hs (C.splitDifferential hd x hp)
    (C.splitDifferential_invariant hd x hA hK N hp p hfix) (C.splitDifferential_tangent hd x N hp)

theorem splitCharacter_apply (Y : N.parabolic) :
    (C.splitCharacter hd x N p hA hK hp hs hfix).differential Y =
    tracePair C.defining Hₓ Y.val := C.splitDifferential_apply hd x hp Y

theorem splitCharacter_axis (i : Fin r) (hi : C.splitAxis hd i ∈ N.parabolic) :
    (C.splitCharacter hd x N p hA hK hp hs hfix).differential ⟨_,hi⟩ = 2 * x i :=
  C.splitDifferential_axis hd x hp i hi

end ClassicalFPP.SectionEight.StarCoordinates
