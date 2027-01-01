import SharedGK.Modules.Basic
import AlgebraicFPP.RestrictedStandardPlanes
import AlgebraicFPP.RealPlaneComponents
import AlgebraicFPP.RealOrdinaryEmbedding
import AlgebraicFPP.VoganRealSpectrum
import AlgebraicFPP.VoganQuaternionicSpectrum
import AlgebraicFPP.OrthogonalLabelCharacters
import AlgebraicFPP.IntegralOrdinaryReferences
import AlgebraicFPP.Paper

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
variable {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra


open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

open Rows
variable {J l : Type} [Group J] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair J l}

open RealPlane Langlands.LinearAlgebraicGroups

/-- Evaluation on the full standard module at the identity of the group.
The compact action is that of the full product of orthogonal planes.
The two scalar summands in the differential are the half density and
the continuous parameter. -/
def FullPlaneEvaluation (M : Matrices D (m+1) false)
    (C : ReflectionPair R.pair Q) (ℓ : Fin (m+1) → ℕ) (Y : GK.{0} Q) : Prop :=
  (∀ x, C.p x = 0 → Y.lieAction x = 0) ∧
  ∃ (B d : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing d) (_ : LieAlgebra ℂ d)
    (L : GKCoordinates B d) (_ : L.Presentation) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (p : Fin (m+1) → d →ₗ⁅ℂ⁆ planeLie)
    (c : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B)
    (ψ : GroupLike ℂ B) (t : D.h → AlgebraicGroupLieAlgebra ℂ B)
    (j : PlaneProduct m →* J) (σ : Representation ℂ (PlaneProduct m) Z.V)
    (e : Y.V →ₗ[ℂ] Z.V),
    Nonempty (DiscretePlaneTensorRealization Z ℓ p c ψ) ∧
    (χ.value : B) = 1 ∧
    (∀ H, (N.parabolicData.parabolicPair.inclusion (t H)).val = H.val.val) ∧
    (∀ H i, p i (L.inclusion (t H)) = M.q H i • planeH) ∧
    N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ ∧
    PlaneProduct.BlockDeterminant C.cosets j ∧
    (∀ b : B →ₐ[ℂ] ℂ, ∃ k, j (PlaneProduct.points c b) = C.i k ∧
      R.point k = b.comp N.parabolicData.compact.coordinate.toAlgHom) ∧
    (∀ b z, σ (PlaneProduct.points c b) z = atPoint b Z.coaction z) ∧
    (∀ s y, e (Y.compactAction (j s) y) = σ s (e y)) ∧
    (∀ x (X : N.parabolicData.parabolic), C.p x = X.val → ∀ y,
      e (Y.lieAction x y) = Z.action (N.parabolicData.projection X) (e y) +
        (N.halfDensity.differential X + χ.differential X) • e y) ∧
    (∀ u v, (∀ k, e (Y.compactAction k u) = e (Y.compactAction k v)) → u = v)

/-- The restricted standard module embeds in ordinary induction from
the determinant-one intersection. In particular both orientations of
any quotient come from this same induction. -/
theorem FullPlaneEvaluation.paired {M : Matrices D (m+1) false}
    {C : ReflectionPair R.pair Q} {ℓ : Fin (m+1) → ℕ} {Y : GK.{0} Q}
    (h : M.FullPlaneEvaluation (R := R) C ℓ Y) :
    M.PairedStandardSeries (R := R) ℓ C Y := by
  obtain ⟨hz,B,d,_,_,_,_,L,U,N,χ,Z,p,c,ψ,t,j,σ,e,hT,hχ,ht,hp,hspan,hd,hk,hσ,hc,hl,hs⟩ := h
  obtain ⟨W,a,ha,haL⟩ := C.exists_restriction Y hz
  have hdet := PlaneProduct.determinant_one C.cosets j c U.separates hd (by
    intro b
    obtain ⟨k,hk,_⟩ := hk b
    exact ⟨k,hk⟩)
  refine ⟨W,Or.inr ⟨B,d,_,_,_,_,L,U,N,χ,Z,p,c,ψ,t,hT,hχ,hdet,ht,hp,hspan,?_⟩,
    a,ha.surjective,haL⟩
  let X : Representations.{0} P.pairCoordinates := W
  let f : X.V →ₗ[ℂ] Z.V := e.comp a.toLinearMap
  have haK (k) (v : X.V) : a (X.compactAction k v) = Y.compactAction (C.i k) (a v) :=
    a.isIntertwining _ _ k v
  have hc' (b : B →ₐ[ℂ] ℂ) (v : X.V) :
      f (atPoint (b.comp N.parabolicData.compact.coordinate.toAlgHom) X.coaction v) =
        atPoint b Z.coaction (f v) := by
    obtain ⟨k,hj,hr⟩ := hk b
    have hr' : X.compactAction k v = atPoint (R.point k) X.coaction v :=
      (LinearMap.congr_fun (DFunLike.congr_fun X.action_coaction k) v).symm.trans
        (R.action_apply X.coaction k v)
    rw [← hr,← hr']
    change e (a (X.compactAction k v)) = atPoint b Z.coaction (e (a v))
    rw [haK,← hj,hc,hσ]
  have hl' (H : N.parabolicData.parabolic) (v : X.V) :
      f (X.action H.val v) = Z.action (N.parabolicData.projection H) (f v) +
        (N.halfDensity.differential H + χ.differential H) • f v := by
    obtain ⟨x,hx⟩ := C.surjective H.val
    have hax := haL x v
    rw [hx] at hax
    exact (congrArg e hax).trans (hl x H hx (a v))
  have hs' (u v : X.V) (he : ∀ k, f (X.compactAction k u) = f (X.compactAction k v)) :
      u = v := by
    apply ha.injective
    apply C.cosets.separates_on_component j σ (PlaneProduct.negative C.cosets j hd)
      Y.compactAction e hc hs
    intro k
    rw [← haK,← haK]
    exact he k
  obtain ⟨i,hi,_⟩ := N.embedding_of_evaluation χ Z P.preservesBracket hχ X f hc' hl' hs'
  exact ⟨W,i,𝟙 W,hi,inferInstance⟩

/-- The paired-plane restriction formula in the exact form used for
the standard quotient, including repeated exponents. -/
theorem planeRestriction_of_full_evaluation {M : Matrices D (m+1) false}
    {C : ReflectionPair R.pair Q} {Std : Multiset (ℕ × ℝ) → GK.{0} Q → Prop}
    (h : ∀ (ℓ : Fin (m+1) → ℕ), (∀ i, 0 < ℓ i) →
      ∀ (v : Fin (m+1) → ℝ) (Y : GK.{0} Q), Std (planeBlockParameters ℓ v) Y →
        M.FullPlaneEvaluation (R := R) C ℓ Y) :
    M.PlaneRestrictionFormula (R := R) C Std :=
  fun ℓ hℓ v Y hY ↦ FullPlaneEvaluation.paired (R := R) (h ℓ hℓ v Y hY)

#print axioms planeRestriction_of_full_evaluation
end Matrices
end TypeBD
end ClassicalFPP.SectionNine

open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine

open Matrix SectionSix SectionNine.TypeBD Rows TypeC TypeBD.Matrices


/-- Joint hypotheses for the disconnected orthogonal group. The standard
module at paired parameters is specified by its full evaluation laws.
Only the comparison for the whole Levi is assumed. -/
def RealLeviEvaluationInputs : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {m : ℕ} {odd : Bool} (hn : 2 ≤ m+1 ∨ odd = true)
    {N : ℕ} (hN : N = 2*(m+1) + odd.toNat),
    ∀ {A₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
      [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₂)]
      (P : CartanPair A₂ g) (K : CompactRealization A₂)
      (hP : P.AdjointDefinedOverReal)
      (hk : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1),
      ∀ (D : CompactWeightData P) (C : TypeBD.Matrices D (m+1) odd)
      (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₂) ((Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ)),
      D.HasKillingNorm → CompactTorusMap D C.axes 1 →
      (∀ X : P.k, C.phi (complexificationConjugation g X.val) = -(C.phi X.val)ᴴ) →
      (letI := d
       ∀ X, (C.phi (P.inclusion X)).toLin' = lieAction ((Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ) X) →
      let ha := K.linearlyReductive
      let E₀ := ambientPresentation P ha
      ∃ (A₁ l W : Type) (_ : CommRing A₁) (_ : HopfAlgebra ℝ A₁) (_ : LieRing l)
        (_ : LieAlgebra ℂ l) (_ : AddCommGroup W) (_ : Module ℂ W)
        (S : GKCoordinates (ℂ ⊗[ℝ] A₁) l) (R : S.Presentation)
        (σ : RationalRepresentation A₁ W) (T : OrthogonalTypes R σ N),
      ∃ (ι : ReflectionPair (ambient P ha) R.pair) (Γ : PairConjugation S),
      T.det = ι.cosets.det ∧ LastPlaneExtension R ha ι m odd d ∧
      NonnegativeLabels R ha ι T C (by omega : m+1 ≤ N) ∧
      Nonempty (Representation.Equiv ((R.action σ).comp ι.i) (isotropyRepresentation E₀ D)) ∧
      Nonempty (CompactRealization A₁) ∧ Γ.coordinate = CoordinateConjugation.complexification A₁ ∧
      (∀ k, R.conjugatedPoint Γ (ι.i k) =
        ι.i (E₀.conjugatedPoint (P.pairCoordinatesConjugation hP) k)) ∧
      R.conjugatedPoint Γ ι.cosets.r = ι.cosets.r ∧
      (∀ x, realLieConjugation g (ι.p x) = ι.p (Γ.lie x)) ∧
      ∃ Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop,
      UniqueRealQuotients Std ι.cosets.det ∧
      ∀ {E : CompactWeightData P} (L : TypeBD.Matrices E (m+1) odd) (hE : E.HasKillingNorm)
        (F : OrthogonalData R ha L hP (by omega : m+1 ≤ N) σ T),
      F.cover = ι → F.conjugation = Γ → C.Reindexes L →
      (∀ h : odd = false, ∀ (ℓ : Fin (m+1) → ℕ), (∀ i, 0 < ℓ i) →
        ∀ (v : Fin (m+1) → ℝ) (Y : GK.{0} R.pair), Std (planeBlockParameters ℓ v) Y →
          FullPlaneEvaluation (R := E₀) (h ▸ L : TypeBD.Matrices E (m+1) false) F.cover ℓ Y) ∧
      ∀ (X : HC.{0} (ambient P ha)) (hX : Simple X)
      (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (E₀) X H →
      ∀ (η : L.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood ha X →
      ∀ (δ : CompactType A₂) (μ : Fin N → ℕ) (hm : Admissible N μ), column μ 1 ≤ m+1 →
      ∀ (hl : E.IsLowest (Representations.coaction (P := P.pairCoordinates)
        (R := E₀) X.obj) δ)
        (hδ : E.IsHighestWeight δ (weight L.q (planeRow hN μ)))
        (Z : HC.{0} R.pair)
        (f : Representation.IntertwiningMap (Z.obj.compactAction.comp F.cover.i)
          X.obj.compactAction),
        Simple Z → (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (F.cover.p x) (f v)) →
        (Function.Bijective f ∨ Function.Bijective fun v ↦
          (f v,f (Z.obj.compactAction F.cover.cosets.r v))) →
        (T.label μ).Occurs (inCoordinates R Z).coaction →
        (∃ B : (inCoordinates R Z).InvariantHermitianForm F.conjugation, B.toForm.Nondegenerate) →
        RealLeviSpectrum R ha L hE hn hN K hP hk T X hm Std F Z

theorem RealLeviEvaluationInputs.labels (h : RealLeviEvaluationInputs)
    (dw : SphericalAdjointStatement) : OrthogonalLabelCharacters := by
  intro g _ _ _ _ _ m odd hn N hN A₂ _ _ _ P K hP hk D C d hD ht hs hd
  obtain ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,Std,huniq,hf⟩ :=
    h hn hN P K hP hk D C d hD ht hs hd
  refine ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,Std,huniq,?_⟩
  intro E L hE F hc hγ hC
  obtain ⟨hplane,hchar⟩ := hf L hE F hc hγ hC
  refine ⟨fun h ↦ planeRestriction_of_full_evaluation
    (R := ambientPresentation P K.linearlyReductive) (hplane h),?_⟩
  intro X hX H hH η hχ hgood δ μ hμ hlen hlo hδ Z f hZ hLie hcover hocc hform
  exact RealLeviSpectrum.standard R K.linearlyReductive L hE hn hN K hP hk T X hμ dw F Z
    (hchar X hX H hH η hχ hgood δ μ hμ hlen hlo hδ Z f hZ hLie hcover hocc hform)

#print axioms RealLeviEvaluationInputs.labels
end ClassicalFPP.ABPTV

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine

open ClassicalLinearRealGroup Complexification
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionFour

open SectionSeven

/-- The application of Sections 6 and 9 to Theorem 1.1. The three
hypotheses for the genuine series remain as in PrincipalDescent. -/
theorem theorem11_of_levi_evaluation (H : ClassicalLinearRealGroup G)
    (hc : ClassicalLieClassification) (hdw : ComplexClassicalFirstLevel H)
    (hkv : LeftGoodRangeTheorem)
    (hw : ScalarCircle.UnitaryDegrees)
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hord : SectionFour.OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hQuaternionicKS : SectionFive.QuaternionicStandardIntertwinersStatement.{0})
    (hord₅ : SectionFive.OrdinaryCorrespondenceStatement)
    (planes : PlaneInductionTheorems) (laws : SplitOrdinaryCorrespondence)
    (ints : FinePrincipalIntegrals) (dw : SphericalAdjointStatement)
    (hr : RealLeviEvaluationInputs) (hq : QuaternionicLeviTheorem) :
    LeftTheorem11 G H :=
  theorem11_of_classical_cases H hc hdw hkv hw hRelScalar hIntegrals hSplitImage
    hSRV hord hQuaternionicKS hord₅
    (orthogonal_descent_of_integral planes laws ints integral_projection)
    (hr.labels dw) (hq.angular_characters dw)

#print axioms theorem11_of_levi_evaluation
#check theorem11_of_levi_evaluation
end ClassicalFPP.ABPTV
