import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLabelCharacters
import AlgebraicFPP.RealPlaneInduction
import AlgebraicFPP.VoganRealSpectrum

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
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


/-- The doubled group with the standard compact labels, the ordinary
Langlands parameters and the full Levi correspondent. At an even
rank with paired real characters we use the full compact picture of
ordinary induction. No restriction of the standard module and no
comparison with a single tensor factor occurs in this statement. -/
def RealLeviTheorem : Prop :=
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
      (∀ h : odd = false, FullPlaneInduction (R := E₀)
        (h ▸ L : TypeBD.Matrices E (m+1) false) F.cover Std) ∧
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

theorem RealLeviTheorem.labels (h : RealLeviTheorem) (dw : SphericalAdjointStatement) :
    OrthogonalLabelCharacters := by
  intro g _ _ _ _ _ m odd hn N hN A₂ _ _ _ P K hP hk D C d hD ht hs hd
  obtain ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,Std,huniq,hf⟩ :=
    h hn hN P K hP hk D C d hD ht hs hd
  refine ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,Std,huniq,?_⟩
  intro E L hE F hc hγ hC
  obtain ⟨hplane,hchar⟩ := hf L hE F hc hγ hC
  refine ⟨fun h ↦ FullPlaneInduction.restriction (R := ambientPresentation P K.linearlyReductive)
    (hplane h),?_⟩
  intro X hX H hH η hχ hgood δ μ hμ hlen hlo hδ Z f hZ hLie hcover hocc hform
  exact RealLeviSpectrum.standard R K.linearlyReductive L hE hn hN K hP hk T X hμ dw F Z
    (hchar X hX H hH η hχ hgood δ μ hμ hlen hlo hδ Z f hZ hLie hcover hocc hform)

#print axioms RealLeviTheorem.labels
end ClassicalFPP.ABPTV
