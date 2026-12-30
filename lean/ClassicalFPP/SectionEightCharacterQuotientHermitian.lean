import ClassicalFPP.SectionEightCharacterPlaneComparison
import ClassicalFPP.SectionEightCharacterQuotientForm
import AlgebraicFPP.StarPositivePair

/-! The long intertwiner and the compact integral yield a normalized form even at singular parameters. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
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
theorem character_quotient_hermitian {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
    (ht : |t| ≤ 1/2)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ D, C.determinantTrace (t:ℂ) (P.inclusion D) =
      tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
    (hχ' : ∀ k, R.point k (η : ℂ ⊗[ℝ] A) = (F ξ).character k)
    {μ : CompactType A}
    (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
    (hb : ∀ k v, b (R.action μ.action k v) = (F ξ).character k * b v)
    {J : HC.{0} R.pair} (π : (F ξ).cyclicModule ⟶ J)
    (hJ : Simple J) (hq : Function.Surjective (GK.linear π.hom))
    (hπ : GK.linear π.hom (F ξ).generator ≠ 0) :
    ∃ Z : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ, HermitianOn R J Z ∧
      ∀ u : μ.isotypic (inCoordinates R J).coaction, u.val ≠ 0 → 0 < (Z u u).re := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hp (k : K.K) : (P.pairCoordinatesConjugation hP).coordinate.point (K.complexPoints k) =
      K.complexPoints k := complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hdif (x : I → ℝ) (Y : q) (v : (X x).obj.V) :
      (F x).value ((X x).obj.lieAction Y.val v) =
        C.inducingDifferential hd T hδ (t:ℂ) x Y * (F x).value v := by
    rw [C.inducing_apply]
    exact (hF x x).differential Y v
  obtain ⟨_,B,hB,_⟩ := C.split_pairing hd T hδ (t:ℂ) ξ K
    (P.pairCoordinatesConjugation hP) (fun _ ↦ rfl) hp hr (F ξ) (F (-ξ))
    η hη hχ' (hχ _ _) (hdif ξ) (hdif (-ξ))
  obtain ⟨p,hp',_⟩ := C.signed_operators hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc
    T hδ ht (C.family_action hd t X F hF ε hs e he U hu hc T hδ) hξ hn (longest r)
  change GK.linear p.hom (F ξ).vector = (F (-ξ)).vector at hp'
  have hv := (congrArg (fun v ↦ B.form v (F ξ).vector) hp').trans hB
  obtain ⟨G,hG,hpos⟩ := B.form_on_character_quotient K.linearlyReductive p (F ξ)
    (hF ξ ξ).separates hv b hb π hq hπ
  exact hermitian_on_of_positive_pair K hP hJ G hG hpos

end StarCoordinates

end ClassicalFPP.SectionEight
