import SharedGK.Modules.Basic
import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.AngularOpposition
import AlgebraicFPP.AngularSpectrum
import AlgebraicFPP.RealRootNormalization
import AlgebraicFPP.CartanTwistedSimple
import AlgebraicFPP.RegularSplitCartan
import AlgebraicFPP.RegularSplitStabilizer

/-! Compact root generators of a real split Cartan. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction OrdinaryInduction.Angular SectionSeven ABPTV InnerConjugacy
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)

local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g

theorem angular_adjoint (C : PositiveCartan (G)) (hC : P.StableCartan C)
    (i : Pos C) (R : RootPair C i (θ)) :
    ∃ c : ℂ, P.compactAdjoint (angular R.E R.F) = c • angular R.E R.F := by
  have ha : P.compactAdjoint R.E ∈ space C (-Angular.root C i) :=
    P.root_adjoint_opposite C hC i.val (E := R.E)
      (space_bracket C (a := Angular.root C i) (x := R.E) R.positive)
  rw [space_span C (a := -Angular.root C i) (neg_dim C i) R.negative R.triple.f_ne_zero] at ha
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  have hE := hc.symm
  have hθ : (θ) R.F = -R.E := by
    have hh := SectionSix.parabolic_complexTheta_involutive (P := P) R.E
    rw [R.reversed, map_neg, neg_eq_iff_eq_neg] at hh
    exact hh
  have hcomm (Y : G) : (σ) ((θ) Y) = (θ) ((σ) Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul z x => simp only [complexificationLieEquiv_tmul,complexificationConjugation_tmul]
  have ho : P.compactAdjoint ((θ) R.E) = (θ) (P.compactAdjoint R.E) := by
    rw [CartanPair.compactAdjoint, hcomm, CartanPair.compactAdjoint, map_neg]
  have hF : P.compactAdjoint R.F = c • R.E := by
    have hn : P.compactAdjoint (-R.F) = -P.compactAdjoint R.F := by
      simp only [CartanPair.compactAdjoint, map_neg]
    rw [R.reversed, hn, hE, map_smul, hθ, smul_neg, neg_inj] at ho
    exact ho
  have hx : P.compactAdjoint (R.E - R.F) = P.compactAdjoint R.E - P.compactAdjoint R.F := by
    simp only [CartanPair.compactAdjoint, map_sub, neg_sub_neg, neg_sub]
  refine ⟨c,?_⟩
  rw [angular, P.compactAdjoint_smul, hx, hE, hF, map_neg, Complex.conj_I]
  module

variable (H : ℂ ⊗[ℝ] g) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [P.pairCoordinates.Presentation]
  (K : CompactRealization A) [PreconnectedSpace K.K]
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "u" => rationalStabilizerRestriction P.adjoint H

include K hc in
theorem angular_sign (h : CartanEquivariant P) (i : Pos C) (R : RootPair C i (θ)) :
    PreservesLine P.pairCoordinates (u).toAlgHom (angular R.E R.F) := by
  intro p
  let r := p.comp (u).toAlgHom
  let k := atPointLieEquiv r P.adjoint P.preservesBracket
  have he : k H = H := (atPointLieEquiv_apply _ _ _ _).trans (stabilizer_point P H p)
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  have hk (Y : C.h) : k Y.val = Y.val :=
    centralizer_pointwise C k (compact_fixesCenter P K r) hc he Y.val
      ((regular_centralizer C.h hreg _).mp Y.property)
  have ht (x : G) : k ((θ) x) = (θ) (k x) := by
    letI := P.adjoint
    have hm := atPoint_natural r (c := P.adjoint) (d := P.adjoint) (θ).toLieHom.toLinearMap h x
    rw [show k ((θ) x) = atPoint r P.adjoint ((θ) x) from atPointLieEquiv_apply _ _ _ _,
      show k x = atPoint r P.adjoint x from atPointLieEquiv_apply _ _ _ _]
    exact hm
  have hu : atPoint r P.adjoint (angular R.E R.F) = k (angular R.E R.F) :=
    (atPointLieEquiv_apply _ _ _ _).symm
  change atPoint r P.adjoint _ = _ ∨ atPoint r P.adjoint _ = _
  rw [hu]
  exact R.sign k hk ht

include K hr hp hc in
/-- The compact conditions for all simple passages are automatic
when the Cartan involution acts by minus one on the Cartan subalgebra. -/
theorem angular_roots (h : CartanEquivariant P) (hs : ∀ Y : C.h, (θ) Y.val = -Y.val) :
    AngularRoots C P.pairCoordinates (u).toAlgHom (θ) := by
  intro i
  obtain ⟨R⟩ := root_pair_exists C i (θ) hs
  have hk : angular R.E R.F ∈ P.k :=
    (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mpr
      (R.fixed (SectionSix.parabolic_complexTheta_involutive (P := P)))
  exact ⟨R, angular_sign P H K C hc h i R, simultaneous_weights P _ hk
    (angular_adjoint P C (regular_split_stable P H hr hp C hc) i R)⟩

end ClassicalFPP.OrdinaryGrading
