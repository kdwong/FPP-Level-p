import ClassicalFPP.SectionEightCharacterPlaneGeneration
import ClassicalFPP.SectionEightSignedOperators
import ClassicalFPP.SectionEightSplitAreaTrace
import ClassicalFPP.SectionEightCyclicQuotientTrace
import AlgebraicFPP.CompactRealization

/-! Comparison on the simple quotient retaining the compact character, including singular parameters. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open SectionNine Signed Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  [R : P.pairCoordinates.Presentation]

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "M" => stabilizerGroup P (C.splitElement hd) R
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)

open PlaneOperators DualTraceFamilies
variable (t : ℝ)
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ x, CharacterCoefficient R (X x))
  (hχ : ∀ x y, (F x).character = (F y).character)
  (hF : ∀ x y, (F x).InducingEvaluation (stabilizerGroup P (C.splitElement hd) R)
    (C.splitParabolic hd) (fun Z ↦ splitExponent δ x (C.axial hd Z.val) +
      C.residualTrace hd (t:ℂ) Z.val) (X y))
  {τ : CompactType A}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ x k v, C.exteriorDirection hd ε (e (R.action τ.action k v)) =
    (F x).character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : ∀ x, (Fin (r+1) → ℂ) ≃ₗ[ℂ] (R.action τ.action).IntertwiningMap (X x).obj.compactAction)
  (hu : ∀ x z v, (F x).value (U x z v) = areaDual δ z (e v))

variable (hc : ∀ x, ∀ Y : P.k, (X x).obj.lieAction Y.val (F x).vector =
    C.determinantTrace (t:ℂ) Y.val • (F x).vector)

include hA hK K hP hr hχ hF hs he hu hc in
theorem character_plane_comparison {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
    (ht : |t| ≤ 1/2) (hε : ε*t = -|t|)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ D, C.determinantTrace (t:ℂ) (P.inclusion D) =
      tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
    (hχ' : ∀ k, R.point k (η : ℂ ⊗[ℝ] A) = (F ξ).character k)
    {μ : CompactType A} (hdim : μ.dim = 1)
    (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
    (hb : ∀ k v, b (R.action μ.action k v) = (F ξ).character k * b v)
    {J : HC.{0} R.pair} (π : (F ξ).cyclicModule ⟶ J)
    (H : (inCoordinates R J).InvariantHermitianForm (P.pairCoordinatesConjugation hP))
    (hJ : Simple J) (hH : H.toForm.Nondegenerate)
    (hπ : GK.linear π.hom (F ξ).generator ≠ 0) :
    Nonempty (PlaneComparison R (P.pairCoordinatesConjugation hP) J μ τ ξ δ t ε) := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hp (k : K.K) : (P.pairCoordinatesConjugation hP).coordinate.point (K.complexPoints k) =
      K.complexPoints k := complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hdif (x : I → ℝ) (Y : q) (v : (X x).obj.V) :
      (F x).value ((X x).obj.lieAction Y.val v) =
        C.inducingDifferential hd T hδ (t:ℂ) x Y * (F x).value v := by
    rw [C.inducing_apply]
    exact (hF x x).differential Y v
  obtain ⟨B,s,hB,hpos,orth⟩ := C.split_area_trace hd T hδ (t:ℂ) ξ K
    (P.pairCoordinatesConjugation hP) (fun _ ↦ rfl) hp hr (F ξ) (F (-ξ))
    ε hs e (he ξ) (U ξ) (hu ξ) (U (-ξ)) (hu (-ξ)) η hη hχ' (hχ _ _) (hdif ξ) (hdif (-ξ))
  obtain ⟨p,hp',ha⟩ := C.signed_operators hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc
    T hδ ht (C.family_action hd t X F hF ε hs e he U hu hc T hδ) hξ hn (longest r)
  refine B.comparison_on_cyclic_quotient p (F ξ) π H hdim b hb (hF ξ ξ).separates
    hJ hH hπ K.complexPoints K.separating K.regular hp hξ hn ht hε ?_ ha
    (C.character_plane_generation hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc T hδ ht hε hξ hn) hpos orth
  change GK.linear p.hom (F ξ).vector = (F (-ξ)).vector at hp'
  have heq := (congrArg (fun v ↦ B.form v (F ξ).vector) hp').trans hB
  exact (congrArg (fun z : ℂ ↦ 0 < z.re) heq).mpr (by norm_num)

end ClassicalFPP.SectionEight.StarCoordinates
