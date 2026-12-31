import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFibreAdmissible
import AlgebraicFPP.PlaneCoefficientGrade
import AlgebraicFPP.PlaneRotationShifts
import AlgebraicFPP.CartanTwistedSimple
import AlgebraicFPP.PlaneSimpleAtCollision
import AlgebraicFPP.PlaneSignedLift
import AlgebraicFPP.CompactTopology

/-! The genuine exceptional comparison on a retained orthogonal factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
variable [MeasurableSpace K.K] [BorelSpace K.K]
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
    (D₀ : BottomLayerCartan D Q)
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)



variable (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
local notation "B₁" => signedAxes e o
local notation "T₁" => T.reorient (axisFlips o)


variable [PreconnectedSpace K.K] {v : FullIndex s t 0 1 → ℝ}
    {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)}

local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {F₀ : SplitMatrices P (rank α β) J₀}
    [pc : (splitLevi P (F₀.H a.val)).Presentation]
    [pL : (splitLevi P (F₀.H (face x a))).Presentation]
    (Z : Representations.{0} (splitLevi P (F₀.H a.val)))
    (G : PlaneFlags P (splitLevi P (F₀.H a.val)) (Fin (rank α β) → ℂ) (rank α β))
    (hnz : ∀ i, F₀.axis i ≠ 0)
    (hperp : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F₀.axis i) (F₀.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F₀.axis i) (F₀.axis i) = n)

local notation "B" => rationalStabilizerCoordinate P.adjoint (F₀.H a.val)
local notation "M₀" => splitLevi P (F₀.H (face x a))
local notation "ν" => parameter 2 x
local notation "ξ" => parameter 2 (slope (I₀))
local notation "ζ" => F₀.direction a hnz hperp (I₀)
local notation "mod₀" => G.member Z ν ξ
local notation "ev₀" => G.eval Z ν ξ
local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

open SpinClifford
local notation "pp" => (G.flag a).parabolicData

include D₀ hn in
theorem exceptional_on_ray (pr : Parameters C v x)
    (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (orders : BlockOrders x (I₀) a b)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (inner : Inner P)
    (hcoord : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (hZ : Z.IsIrreducible)
    (hzero : ∀ (Y : SRV.elementCentralizer (F₀.H a.val)) (v : Fin (rank α β) → ℝ),
      Y.val = F₀.H v → Z.action Y = 0)
    (hG : ∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (F₀.H a.val))
      (F₀.H d.val) (G.flag d))
    (hproj : ∀ d X, (G.split d).projection X = (F₀.dualAxes a hnz hperp).coordinates X.val)
    {I Γ R H₀ E V X W : Type} [Group Γ] [Group H₀] [Fintype I]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    (u : V) (row : EvenRow C.degree u) (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (pair : PairedAxes (rank α β) I)
    (spin : Representation ℂ Γ R) [IsIrreducible spin]
    (dim : finrank ℂ R * 2 ^ (rank α β) = finrank ℂ X)
    {p : H₀ →* K.K} (σ : Representation ℂ K.K (W ⊗[ℂ] X))
    (A₀ : Contraction p (adjointAt K.complexPoints P.pairCoordinates).dual
      (typeAt K.complexPoints μ).dual σ E (I → ℂ) V X)
    (hp : PlaneContraction A₀ F pair Complex.I u (I₀) j ζ)
    (target : σ.Equiv (typeAt K.complexPoints τ).dual)
    (torus : Fin (rank α β) → End ℂ V)
    (eigen : row.HasTorus torus)
    (b₀ : V →ₗ[ℂ] X →ₗ[ℂ] (Fin μ.dim → ℂ))
    (hb : RowPairing A₀.rows.toLinearEquiv b₀ torus (spinWeightOp F pair Complex.I))
    (J : PlaneFibre C.degree u F pair Complex.I spin b₀ torus (planeSource (G.flag a) μ) Z.coaction)
    (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ B)
    (hrot₀ : ∀ i, J.rotation i = tangentFunctional B (rot i))
    (hgen : ∀ i, ((splitLevi P (F₀.H a.val)).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane C.fit (B₁) i)).val)
    (L : AlgebraicKnappSteinFamily (mod₀))
    {R₁ : PairedLines (Fin (rank α β) × Bool) J₀} {Θ : Matrix J₀ J₀ ℂ}
    (W₀ : OrthogonalPlanes F₀ R₁ Θ)
    (hL : ∀ X i j, F₀.L (complexificationConjugation g X) i j = conj (F₀.L X i j))
    (htrot : ∀ i, F₀.L (D.h.incl (pairedPlane C.fit (B₁) i)).val = Complex.I • R₁.circle i)
    (trial : Trial F₀ R₁ τ.action C.degree j Complex.I)
    (hrank : Fintype.card J₀ + 1 = 4*rank α β + 2*(SectionSeven.multiplicity α β+1))
    (hodd : Fintype.card trial.I + 1 = 2*rank α β + 2*(SectionSeven.multiplicity α β+1))
    (root : F₀.OnCoroots 2 (par) L (ev₀))
    (ht : RestrictionAtWalls (R := R₁) (θ := Complex.I) (n := n) (l := C.degree)
      (x := x) (h := h) (Z := Z) (fun i ↦ (1/2:ℂ) • rot i) G L)
    (U₀ : CommonInner F₀ (rationalStabilizerRestriction P.adjoint (F₀.H (face x a)))
      (2*n⁻¹) G ν ξ (M₀) a x (I₀))
    (fin : FiniteDimensional ℂ
      ((U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z ⟶
       (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z))
    (split : ∀ {V : Representations.{0} (M₀)}
      (f : V ⟶ (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)
    (S : PairedLines.Signed R₁ Θ 1)
    (cR : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J₀ → ℂ))
    (hcR : ∀ t, PlaneRotation.deriv cR t = F₀.L (P.inclusion t))
    (hreal : ∀ E i j, PlaneRotation.deriv cR ((CoordinateConjugation.complexification A).tangent E) i j =
       conj (PlaneRotation.deriv cR E i j))
    (prod : FullLinearBlocks (F := F₀) S cR a Z C.degree x h)
    (hi₀ : U₀.OrderedIntegrals Z fin split D L)
    (Y : HC.{0} ρ.pair) (hy : Simple Y) (ho : μ.Occurs (obj Y).coaction)
    (hχ : ∃ C : PositiveCartan (ℂ ⊗[ℝ] g), C.HasRealInfinitesimalCharacter (obj Y).action)
    (hs : ∃ d, Dominant (par origin) d ∧ IsSubquotient (obj Y) ((mod₀) origin d)) :
    ∃ (J : Ray → HC.{0} ρ.pair)
      (F : PlaneFamily C x h j P K.complexPoints (fun u ↦ (mod₀) u a) (fun u ↦ obj (J u)) μ τ),
      J origin = Y ∧ SectionFive.ResidualSigns (P.pairCoordinatesConjugation F.family.real)
        (obj Y) μ τ := by
  have pl := pr.planes gap
  have hf := J.finite (fun i ↦ (pl.degrees i).1)
  have hS := J.inducing_strings Z rot hrot₀
  obtain ⟨H,hH,hgrade,hh,hpos,k,hrot,hor⟩ :=
    G.oriented_at_grade C e o Z W₀ hL htrot (hG a) hzero
  let d := fun i ↦ (splitLevi P (F₀.H a.val)).inclusion (rot i)
  have hd (i) : (d i).val = (k i).val := (hgen i).trans (hrot i).symm
  have hrot₁ (i) : (pp).ambientPair.inclusion (rot i) = (k i).val :=
    (DFunLike.congr_fun ((hG a).tangent (F₀.split a.val)) (rot i)).symm.trans (hd i)
  have hshift : PlaneRotation.SmallShifts d :=
    W₀.small_shifts a H hgrade d (fun i ↦ (hd i).symm ▸ (k i).property) Complex.I_mul_I
      (fun i ↦ by change F₀.L (d i).val = _; rw [hd,hrot,map_smul,htrot])
  have hcircle (i) : F₀.L ((splitLevi P (F₀.H a.val)).inclusion
      ((1/2:ℂ) • rot i)).val = Complex.I • R₁.circle i := by
    rw [map_smul]
    change F₀.L ((1/2:ℂ) • (d i).val) = _
    rw [hd,hrot,smul_smul,show (1 / 2 : ℂ) * 2 = 1 by norm_num,one_smul,htrot]
  letI : ConnectedSpace K.K := ConnectedSpace.mk (toPreconnectedSpace := inferInstance)
    (show Nonempty K.K from ⟨(1 : K.K)⟩)
  have hθ := cartanEquivariant_of_connected (P := P) K.connected
  obtain ⟨c,hc,hneg⟩ :=
    G.negative_on_coefficient K C e T o Z K.connected hz hμ hZ (hG a) Y hy ho hs j
  have sim : U₀.RelativeSimple Z fin split D μ :=
    U₀.simple_of_linear Z fin split pl D W₀ S cR hcR K.connected (hG a)
      (fun b ↦ W₀.signed_lift S cR hcR b K (T₁) hreal C.fit Complex.I_mul_I htrot) prod
  obtain ⟨R₂⟩ := ray_operators_of_simple K hP W₀ hθ (fun i ↦ (1/2:ℂ) • rot i) hcircle
    trial hZ hS hzero hnz hperp hn G hrank hodd pl hj.toFirstDegree hG hproj
    hf L root ht D μ U₀ fin split sim hi₀
  have he (z : (pp).parabolic) : ζ z.val = ξ ((G.split a).projection z) := by
    rw [hproj]
    rfl
  exact G.family_of_strings Z ν ξ K C D₀ e T o pr gap hj orders hP h24 inner hcoord hz hμ
    hZ hf (hG a).surjective ζ (F₀.direction_real a hnz hperp _)
    (F₀.direction_compact a hnz hperp _) he H hH hh hpos k hrot hor u row F pair Complex.I
    Complex.I_mul_I spin dim σ A₀ hp target torus eigen b₀ hb J rot hshift hrot₀ hrot₁ c hc hneg
    L R₂.root R₂.wall R₂.N R₂.hn R₂.hstage Y hy ho hχ hs

#print axioms exceptional_on_ray
end PlaneFlags
end ClassicalFPP.SectionSeven
