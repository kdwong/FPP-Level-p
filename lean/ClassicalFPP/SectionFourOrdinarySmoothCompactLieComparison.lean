import ClassicalFPP.SectionFourOrdinarySmoothCompactComparison
import ClassicalFPP.SectionFourOrdinarySchemeNormalization
import ClassicalFPP.SectionFourOrdinaryRealTangentSum
import ClassicalFPP.OrdinarySmoothQuotientTransport
import ClassicalFPP.OrdinarySmoothCompactTransport

/-! The normalized Lie action in the smooth compact realization of ordinary induction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (weight : Fin n → ℤ) (hweight : Antitone weight) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, weight i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry (n := n) s hs hpos weight hweight hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "TC" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs weight
local notation "Areal" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of Areal)
local notation "K" => points ℝ XK ℝ
local notation "ε" => CompactRealPoints.pointHom Areal
local notation "P₀" => originalSymplecticCartanPair n

private local instance compactGroupObject : GrpObj (XK ↘ Spec (.of ℝ)) :=
  (originalSymplecticCompactScheme n).grp

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private local instance compactSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ Areal))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : Smooth (XK ↘ Spec (.of ℝ)) := compactSmooth (n := n)
private local instance : TopologicalSpace K := realPointsTopology XK
private local instance : ChartedSpace (Fin (realPointsDimension XK) → ℝ) K := realPointsChartedSpace XK
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)

local notation "Oreal" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "ξ" => complexPointHom Oreal

/-- The compact evaluation equivalence intertwines the ordinary action
with a Lie action satisfying compact covariance, the compact
differential, and the normalized evaluation identity on the actual
real parabolic tangent. The same equivalence transports each prescribed
ordinary quotient, with equality on every original induced vector. -/
theorem centralOrdinary_exists_smoothCompactLieEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (TC))
    (hJ : (centralOriginalInductionGeometry s hs hpos weight hweight hlen hform).SameCompactRestrictions J)
    (r : centralSplitFunctions s hs)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (F : SplitFlagSmoothScheme r.val) (Z : GKModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    let S := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let π := (pointRepresentation S.coaction).comp ε
    let σ := (pointRepresentation Z.coaction).comp ξ
    let W := smoothLocallyFinitePart chartK (coind i₀ σ)
    let _ : AddCommGroup W.toSubmodule := Submodule.addCommGroup (R := ℂ) W.toSubmodule
    let iP := centralOrdinarySchemeRealLieEquiv hs hpos weight hweight hlen hform J r hr F
    let κ := centralOrdinarySchemeNormalizedCharacter hs hpos weight hweight hlen hform r F ν
    ∃ (e : Representation.Equiv π W.toRepresentation)
      (Γ : g →ₗ⁅ℂ⁆ Module.End ℂ W.toSubmodule),
      (∀ x k, (e x).val.val k = N.parameterEvaluation (P₀).preservesBracket χ Z (π k x)) ∧
      (∀ Y x, e (S.action Y x) = Γ Y (e x)) ∧
      (∀ k Y w, W.toRepresentation k (Γ Y w) =
        Γ (atPoint (ε k).ofConv (P₀).pairCoordinates.adjoint Y) (W.toRepresentation k w)) ∧
      (∀ Y w, Γ (1 ⊗ₜ[ℝ] originalCompactRealTangent n Y) w =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := chartK) (coind i₀ σ)) Y w) ∧
      (∀ (Y : F.RealParabolicLie) (w : W.toSubmodule),
        let p : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] (iP Y).val, (iP Y).property⟩
        (Γ p.val w).val.val 1 =
          Z.action (N.parabolicData.projection p) (w.val.val 1) +
            deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0 • (w.val.val 1)) ∧
      ∀ (Q : GKModule (P₀).pairCoordinates) (q : S ⟶ Q)
        (_ : Function.Surjective (GKModule.linearMap q)),
        ∃ q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Q.coaction).comp ε),
          Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
            ∀ x, q' (e x) = GKModule.linearMap q x := by
  intro N χ S π σ W _ iP κ
  obtain ⟨E, hE, heval⟩ :=
    centralOrdinary_exists_smoothCompactEquiv hs hpos weight hweight hlen hform J hJ Z ν
  let e : Representation.Equiv π W.toRepresentation := E.ofBijective hE
  let ev := N.parameterEvaluation (P₀).preservesBracket χ Z
  have he₁ (x : S.V) : (e x).val.val 1 = ev x := by
    have hπ : π 1 x = x :=
      congrArg (fun L : Module.End ℂ S.V ↦ L x) (map_one π)
    exact (heval x 1).trans (congrArg ev hπ)
  let pY (Y : F.RealParabolicLie) : N.parabolicData.parabolic :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] (iP Y).val, (iP Y).property⟩
  let a : F.RealParabolicLie → spR := fun Y ↦ (iP Y).val
  let Δ (Y : F.RealParabolicLie) : Module.End ℂ Z.V :=
    Z.action (N.parabolicData.projection (pY Y)) +
      deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0 • LinearMap.id
  have hpar (Y : F.RealParabolicLie) (x : S.V) :
      ev (S.action (1 ⊗ₜ[ℝ] a Y) x) = Δ Y (ev x) := by
    have hscalar : deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0 =
        N.halfDensity.differential (pY Y) + χ.differential (pY Y) :=
      (centralOrdinarySchemeNormalizedCharacter_hasDerivAt hs hpos weight hweight hlen hform
        J r hr F ν Y).deriv
    have h := N.parameterEvaluation_action (P₀).preservesBracket χ Z (pY Y) x
    change ev (S.action (pY Y).val x) =
      Z.action (N.parabolicData.projection (pY Y)) (ev x) +
        deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0 • ev x
    exact h.trans (congrArg
      (fun z : ℂ ↦ Z.action (N.parabolicData.projection (pY Y)) (ev x) + z • ev x)
      hscalar.symm)
  have htransport := OrdinaryInduction.exists_smoothCompactLieAction
    (A₀ := (Areal : Type)) (g₀ := spR) (P := (P₀)) (IK := chartK)
    S i₀ σ ε ev (originalCompactRealTangent n) a Δ hpar
    (CompactRealPoints.isSmoothLocallyFinite Areal S.coaction)
    (fun Y x ↦ originalCompactRealTangent_action n S Y x) e he₁
  obtain ⟨Γ, hΓ, hcov, hdiff, hparabolic, hquotient⟩ := htransport
  refine ⟨e, Γ, heval, hΓ, hcov, hdiff, ?_, hquotient⟩
  intro Y w p
  exact hparabolic Y w

end ClassicalFPP.SectionFour
