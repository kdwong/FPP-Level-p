import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrdinarySigns
import AlgebraicFPP.PlanePositiveOrbit
import AlgebraicFPP.PlaneStringsSeparated
import AlgebraicFPP.PlaneRotationDifferential
import AlgebraicFPP.PlaneInducingCharacter

/-! Simplicity and the rotation spectrum recover the positive strings.
No extra condition on the higher discrete-series weights is required. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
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
    (G : PlaneFlags P M U (rank α β))


variable (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
local notation "B₁" => signedAxes e o
local notation "T₁" => T.reorient (axisFlips o)


variable [PreconnectedSpace K.K] {v : FullIndex s t 0 1 → ℝ}
    {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)}

local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)
local notation "mod₀" => G.member Z ν ξ
local notation "ev₀" => G.eval Z ν ξ
local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

open SpinClifford
local notation "pp" => (G.flag a).parabolicData

include D₀ in
theorem family_of_strings (pr : Parameters C v x)
    (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (orders : BlockOrders x (I₀) a b)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (inner : Inner P)
    (hcoord : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (hZ : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (hproj : Function.Surjective (G.flag a).parabolicData.projection)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ z, ζ (complexificationConjugation g z) = conj (ζ z))
    (hk : ∀ z : P.k, ζ z.val = 0)
    (hζ : ∀ z : (G.flag a).parabolicData.parabolic, ζ z.val = ξ ((G.split a).projection z))
    (H : PositiveCartan (ℂ ⊗[ℝ] g)) (hH : P.StableCartan H)
    (hh : H.h ≤ (pp).parabolic) (hpos : positiveRootSubalgebra H.h H.positiveElement ≤ (pp).parabolic)
    (k : Fin (rank α β) → H.h)
    (hrot : ∀ i, (k i).val = (2 : ℂ) • (D.h.incl (pairedPlane C.fit (B₁) i)).val)
    (hor : PlaneRotation.Oriented H (pp).parabolic (Z.action.comp (pp).projection) k)
    {I Γ R H₀ E V X W : Type} [Group Γ] [Group H₀] [Fintype I]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    (u : V) (row : EvenRow C.degree u) (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (pair : PairedAxes (rank α β) I) (θ : ℂ) (square : θ * θ = -1)
    (spin : Representation ℂ Γ R) [IsIrreducible spin]
    (dim : finrank ℂ R * 2 ^ (rank α β) = finrank ℂ X)
    {p : H₀ →* K.K} (σ : Representation ℂ K.K (W ⊗[ℂ] X))
    (A₀ : Contraction p (adjointAt K.complexPoints P.pairCoordinates).dual
      (typeAt K.complexPoints μ).dual σ E (I → ℂ) V X)
    (hp : PlaneContraction A₀ F pair θ u (I₀) j ζ)
    (target : σ.Equiv (typeAt K.complexPoints τ).dual)
    (torus : Fin (rank α β) → End ℂ V)
    (eigen : row.HasTorus torus)
    (b₀ : V →ₗ[ℂ] X →ₗ[ℂ] (Fin μ.dim → ℂ))
    (hb : RowPairing A₀.rows.toLinearEquiv b₀ torus (spinWeightOp F pair θ))
    (J : PlaneFibre C.degree u F pair θ spin b₀ torus (planeSource (G.flag a) μ) Z.coaction)
    (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ B)
    (hshift : PlaneRotation.SmallShifts (fun i ↦ M.inclusion (rot i)))
    (hrot₀ : ∀ i, J.rotation i = tangentFunctional B (rot i))
    (hrot₁ : ∀ i, (pp).ambientPair.inclusion (rot i) = (k i).val)
    (c : B →ₐ[ℂ] ℂ) (hc : c.comp (pp).compact.coordinate.toAlgHom = (T₁).z)
    (hneg : ∀ y, atPoint c Z.coaction y = -y)
    (L : AlgebraicKnappSteinFamily (mod₀))
    {ι : Type} [DecidableEq ι] [Fintype ι] {basis : ι → Spaces (rank α β)}
    (root : OnRelativeRoots basis (par) L (ev₀))
    (wall : PlaneComparisons C.degree j (I₀) (((G.compactPictures Z ν ξ hf).coordinates
        (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) (fun d ↦
          finite_at_compact_points K ((mod₀) origin d) (G.finite Z ν ξ hf origin d) τ)).operators
            (e := par) L root.forward))
    (N : TemperedStage (P := P) (fun u ↦ (mod₀) u a) (fun u ↦ (ev₀) u a))
    (hn : N.N.MeetsCompact)
    (hstage : ∀ u d, ∀ hd : Dominant (par u) d, Sorts x (I₀) u d a →
      ∃ O : N.OtherOrder ((mod₀) u d), ∀ (V : Representations.{0} N.M)
        (i : V ⟶ N.Z) (p : N.Z ⟶ V),
        V.IsIrreducible → i ≫ p = 𝟙 V →
        D.IsLowest (O.induction.obj V).coaction μ →
        O.Restricts i p (L.operator u d a (root.forward u d a (hd.forward a))) ∧
        O.PositiveRestriction i D (L.operator u d (SignedOrder.opposite d)
          (root.forward u _ _ (hd.forward _))))
    (Y : HC.{0} ρ.pair) (hy : Simple Y) (ho : μ.Occurs (obj Y).coaction)
    (hχ : ∃ C : PositiveCartan (ℂ ⊗[ℝ] g), C.HasRealInfinitesimalCharacter (obj Y).action)
    (hs : ∃ d, Dominant (par origin) d ∧ IsSubquotient (obj Y) ((mod₀) origin d)) :
    ∃ (J : Ray → HC.{0} ρ.pair)
      (F : PlaneFamily C x h j P K.complexPoints (fun u ↦ (mod₀) u a) (fun u ↦ obj (J u)) μ τ),
      J origin = Y ∧ SectionFive.ResidualSigns (P.pairCoordinatesConjugation F.family.real)
        (obj Y) μ τ := by
  have R₀ : CompactPlaneRows C.degree (I₀) j (adjointAt K.complexPoints P.pairCoordinates)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) ζ (planeSource (G.flag a) μ) Z.coaction :=
    .mk u row F pair θ square spin dim σ A₀ hp target torus eigen b₀ hb J
  obtain ⟨d,hd,hY⟩ := hs
  have pl := pr.planes gap
  have hp₀ := G.positive_orbit Z ν ξ K a hZ J row eigen hb.spans square
    (fun i ↦ (pl.degrees i).1) _ (fun i ↦ by rw [hrot₀]; exact (Z.differential _).symm)
    hshift (G.occurs Z ν ξ K d a origin origin _ hY ho)
  let S := PlaneFibre.of_separation C.fit (B₁) (T₁) (pp).compact.coordinate J hp₀ (fun i ↦ by
    rw [hrot₀]
    exact plane_tangent (G.flag a) _ _ ((hrot₁ i).trans (hrot i))) c hc hneg
  have hl := G.oriented_lowest Z ν ξ K C D₀ e T o a d _ hY ho hf hcoord hz hμ S
  have hm := G.multiplicity Z ν ξ K a origin (fun i ↦ (pl.degrees i).1) ζ R₀ hl.1
  have hy' := (ABPTV.inCoordinates_simple ρ Y).mp hy
  have hsub := subquotient_moving_first K L root.forward pl orders
    (G.determines Z ν ξ hf a origin) hl _ hy' ho ⟨d,hd,hY⟩ hm N hn hstage
  obtain ⟨Wt⟩ := G.inducing_on_strings Z ν ξ K a hZ hproj ζ hr hk hζ H hH hh hpos
    J row eigen hb.spans square (fun i ↦ (pl.degrees i).1) k (fun i ↦ by
      rw [hrot₀]
      exact plane_tangent_action Z (G.flag a) H hh (k i) _ (hrot₁ i)) hor hy' hχ hl.1 hsub
  exact G.exceptional_family Z ν ξ K C D₀ e T o pr gap hj orders hP h24 inner hcoord hz hμ
    hZ hf S hproj ζ hr hk hζ Wt R₀ L root wall N hn hstage Y hy ho ⟨d,hd,hY⟩

#print axioms family_of_strings
end PlaneFlags
end ClassicalFPP.SectionSeven
