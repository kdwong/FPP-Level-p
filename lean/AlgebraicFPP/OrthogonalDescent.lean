import AlgebraicFPP.CentralRotationQuotient
import AlgebraicFPP.SignatureRotationBase
import AlgebraicFPP.OrthogonalQuotientImages
import AlgebraicFPP.SpinImagesAfterDescent
import AlgebraicFPP.SignatureImageTheorem
import AlgebraicFPP.GoodRangeAllPairs

/-! Sections 6 and 7 after separating the two central characters by Lemma 10.1. -/
noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2200
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix


open ABPTV ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup

open CompactFactor SectionFour

open WithConv

/-- The integral input belongs on the orthogonal quotient. On a
nontrivial double cover the image input concerns only genuine modules. -/
def OrthogonalImagesByDescent : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
    ε ≤ δ → δ ≤ 1 →
      ∀ [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [Nontrivial (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (K : CompactRealization A) [PreconnectedSpace K.K],
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
        HasSignatureAction P →
      ∀ (hθ : P.theta = (signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))) (D : CompactWeightData P) (hD : D.h = (signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)) P)
        (_hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))),
        let ρ := ambientPresentation P K.linearlyReductive
        (R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) →
          HasIntegralProjectionImages (ρP := ρ) P hθ D hD) ∧
        (R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) →
          Nonempty (Fin a ⊕ Fin b) → HasGenuineProjectionImages (ρP := ρ) P hθ D hD R K)

/-- The signature case at the fixed compact Cartan, with no product
decomposition of a nongenuine Levi on the double cover. -/
theorem firstLevel_by_descent {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
    (order : ε ≤ δ) (hδ : δ ≤ 1)
    [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [Nontrivial (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (K : CompactRealization A) [PreconnectedSpace K.K]
        (hr : P.AdjointDefinedOverReal) (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
        (hp : HasSignatureAction P)
        (hθ : P.theta = (signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))) (D : CompactWeightData P) (hD : D.h = (signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)) P)
        (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
        (hn : D.HasKillingNorm)
        (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (hu : UnitarySummandInputs) (hkv : GoodRangeAllPairs) (h : OrthogonalImagesByDescent) :
    FirstLevelAssertion K.linearlyReductive D J := by
  by_cases hz : R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A)
  · exact firstLevel_orthogonal_of_integral_images P hθ D hD K.linearlyReductive order hδ
      hpos R J K hr hk hn hp hu (hkv P K hr hk)
      hz ((h order hδ P K hr hk hp hθ D hD hpos hn R).1 hz)
  rcases isEmpty_or_nonempty (Fin a ⊕ Fin b) with hempty | hne
  · let R₀ : SpinTorus D (Basis.ofEquivFun
        (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)) :=
      { R with z := Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A)
               full_rotation := fun i ↦ isEmptyElim i }
    exact firstLevel_orthogonal_of_integral_images P hθ D hD K.linearlyReductive order hδ
      hpos R₀ J K hr hk hn hp hu (hkv P K hr hk)
      rfl ((h order hδ P K hr hk hp hθ D hD hpos hn R₀).1 rfl)
  have hg : HasGenuineProjectionImages (ρP := ambientPresentation P K.linearlyReductive)
      P hθ D hD R K :=
    (h order hδ P K hr hk hp hθ D hD hpos hn R).2 hz hne
  have had : ∀ v, RationalComodule.atPoint R.z P.adjoint v = v := by
    let := ambientPresentation P K.linearlyReductive
    obtain ⟨Z,U,_,⟨C⟩⟩ := D.fundamental_bottom hn hk hr
    let : U.ambientPair.Presentation := leviGroupPresentation U C.levi_isLinearlyReductive
    exact signature_half_turn P hθ D U C hD (order.trans hδ) hδ R hne
  have hsq : toConv R.z * toConv R.z = 1 := by
    obtain ⟨j⟩ := hne
    rw [← R.full_rotation j]
    let f := pointPullback (F := ℂ) R.restrict
    exact (map_mul f (toConv (halfTurn j)) (toConv (halfTurn j))).symm.trans
      ((congrArg f (halfTurn_square j)).trans (map_one f))
  have hcZ : ∀ q, toConv R.z * q = q * toConv R.z := by
    let := ambientPresentation P K.linearlyReductive
    let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
      Module.Finite.of_surjective P.compactTangentEquiv.toLinearMap P.compactTangentEquiv.surjective
    apply RationalComodule.central_of_tangent K.algebraicPoints hk
    intro T
    apply P.injective_inclusion
    have he := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket
      P.adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ]
        SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (toConv R.z) T
    exact he.symm.trans (had _)
  obtain ⟨A₁,_,_,_,p,hz₀,hker⟩ := rotation_quotient K hk R.z hz hsq hcZ
  obtain ⟨Q,rfl,hQ⟩ :=
    letI := ambientPresentation P K.linearlyReductive
    signature_rotation_base P hθ D hD R hp K had p hker
  obtain ⟨D₀,rfl⟩ := p.weights_surjective Q D
  let L := p.compact_image K
  let : PreconnectedSpace L.K := inferInstanceAs (PreconnectedSpace K.K)
  have hr₀ := p.real_adjoint_base K hr
  have hk₀ := p.connected_base hk
  have hc := p.central_quotient L.linearlyReductive K.linearlyReductive Q K hk
  apply (p.firstLevel_spin_iff_of_genuine_images Q D₀ L.linearlyReductive K.linearlyReductive
    hc hθ hD order hδ hpos R J K hz₀ hker (hkv _ K hr hk) hr hk hn hp hu hg).mpr
  let S := p.quotientTorus (P := Q) (D := D₀) R
  have hs : S.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₁) :=
    congrArg WithConv.ofConv hz₀
  exact firstLevel_orthogonal_of_integral_images Q hθ D₀ hD L.linearlyReductive order hδ
    hpos S J L hr₀ hk₀ hn hQ hu (hkv Q L hr₀ hk₀)
    hs ((h order hδ Q L hr₀ hk₀ hQ hθ D₀ hD hpos hn S).1 hs)

variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
  {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "θ₀" => signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b)

/-- The orthogonal implication in Theorem 1.1 with descent preceding §6. -/
theorem theorem11_signature_by_descent
    (order : ε ≤ δ) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀)
    (hu : UnitarySummandInputs) (hkv : GoodRangeAllPairs)
    (hproj : OrthogonalImagesByDescent) : Theorem11 G H := by
  apply theorem11_of_signature_coordinates order hδ e
  intro _ _ _ A _ _ _ P K hr hk hθ D hD hpos hn R J
  let L₀ := compactColumnData (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b))
  obtain ⟨A',_,_,_,L,p,hk',⟨R'⟩,hp⟩ := signature_matrix_cover P hθ D hD L₀ K hr hk R
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A')) :=
    Module.Finite.of_injective (p.upstairs P).inclusion.toLinearMap (p.upstairs P).injective_inclusion
  obtain ⟨L',hL'⟩ := CompactFactor.exists_preconnected L hk'
  have hq := p.central_quotient K.linearlyReductive L'.linearlyReductive P L' hk'
  refine p.firstLevelAssertion K.linearlyReductive L'.linearlyReductive hq D J ?_
  exact firstLevel_by_descent order hδ (p.upstairs P) L' (p.real_adjoint K L' hr) hk'
    hp hθ (p.weights D) hD hpos hn R' J hu hkv hproj

#print axioms theorem11_signature_by_descent

end ClassicalFPP.SectionSix
