import SharedGK.Modules.Basic
import AlgebraicFPP.GeneralLinearFirstLevel
import AlgebraicFPP.RealSelectedTransfer
import AlgebraicFPP.QuaternionicSelectedTransfer
import AlgebraicFPP.SphericalLemma91

/-! Proposition 9.2. The order and central translate of the entries of
(25) are arbitrary. In particular the chosen negative type does not
require a regular infinitesimal character. -/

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

/-- Real case. In the full orthogonal realization, every Hermitian
module over the prescribed connected constituent has the sign asserted
in Proposition 9.2. The correspondence supplies the indexing of (25). -/
theorem proposition92_real :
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
      ∀ {E : CompactWeightData P} (L : TypeBD.Matrices E (m+1) odd) (hE : E.HasKillingNorm)
        (F : OrthogonalData R ha L hP (by omega : m+1 ≤ N) σ T),
      F.cover = ι → F.conjugation = Γ → C.Reindexes L →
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
        ∀ B : (inCoordinates R Z).InvariantHermitianForm F.conjugation,
        B.toForm.Nondegenerate →
        (∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) →
        ∃ u : Fin (N - column μ 2) → ℝ,
        L.HasInducingSpectrum hE hn hN hm ha K hP hk X u ∧
        ∀ {r : ℕ} (Λ : Fin (r+1) → ℝ)
          (e : Fin (r+1) ≃ (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1))) (c : ℝ),
          (∀ i, Λ i = realSpectrum hN hm u (e i) + c) → Antitone Λ →
          ∀ i : Fin r, 1 < Λ i.castSucc - Λ i.succ →
          ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
            ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (B.toForm v v).re < 0 := by
  intro g _ _ _ _ _ m odd hn N hN A₂ _ _ _ P K hP hk D C d hD ht hs hd
  obtain ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,Std,_,hf⟩ :=
    real_orthogonal_labels hn hN P K hP hk D C d hD ht hs hd
  refine ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,?_⟩
  intro E L hE F hc hγ hC X hX H hH η hχ hno δ μ hμ hlen hlo hδ Z f hZ hLie hcover hocc B hnd hpos
  obtain ⟨u,hu,_,hfac⟩ := (hf L hE F hc hγ hC).2 X hX H hH η hχ hno δ μ hμ hlen
    hlo hδ Z f hZ hLie hcover hocc ⟨B,hnd⟩
  refine ⟨u,hu,?_⟩
  intro r Λ e c hcΛ hΛ i hgap
  refine L.proposition92_real_of_inducing_spectrum R K.linearlyReductive hE hn hN hμ K hP hk
    X hX hlo hδ η hχ hu (External.good_range.right P K hP hk) hno T Z B ?_ Λ e c hcΛ hΛ i hgap
  intro k
  obtain ⟨s,j,ho,hJ,hneg⟩ := hfac k
  exact ⟨s,j,ho,hJ,hneg B hnd hpos⟩

/-- Quaternionic case. The positive scalar factor changes only the common
translate of the spectrum, and the neighboring type occurs for the given
lowest type. -/
theorem proposition92_quaternionic :
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {n : ℕ} [NeZero n]
    {B₁ : Type} [CommRing B₁] [HopfAlgebra ℝ B₁]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B₁)]
    (P : CartanPair B₁ g) (K : CompactRealization B₁)
    (hP : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] B₁, x*x = x → x = 0 ∨ x = 1),
    letI := ambientPresentation P K.linearlyReductive
    ∀ (D : CompactWeightData P) (C : TypeC.Matrices D n)
      (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B₁) ((Fin n ⊕ Fin n) → ℂ)),
      (letI := c
       ∀ t, (C.phi (P.inclusion t)).toLin' = lieAction ((Fin n ⊕ Fin n) → ℂ) t) →
      (∀ y : P.k, C.phi (complexificationConjugation g y.val) = -(C.phi y.val)ᴴ) →
      ∀ hD : D.HasKillingNorm,
      ∀ (X : HC.{0} (ambient P K.linearlyReductive)) (hX : Simple X)
        (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (ambientPresentation P K.linearlyReductive) X H →
      ∀ (η : C.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood K.linearlyReductive X →
      ∀ (δ : CompactType B₁) (μ : Fin n → ℕ) (hm : Antitone μ)
        (hδ : D.IsLowest (inCoordinates (P := P.pairCoordinates) (ambientPresentation P K.linearlyReductive) X).coaction δ)
        (hμ : D.IsHighestWeight δ (weight C.q (row μ))),
      ∃ u : Fin n → ℝ,
        C.HasInducingSpectrum hD hm K.linearlyReductive K hP hk X u ∧
        ∀ B : (inCoordinates (P := P.pairCoordinates) (ambientPresentation P K.linearlyReductive)
          X).InvariantHermitianForm (P.pairCoordinatesConjugation hP),
        B.toForm.Nondegenerate →
        (∃ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates)
          (ambientPresentation P K.linearlyReductive) X).coaction, 0 < (B.toForm v v).re) →
        ∀ {r : ℕ} (Λ : Fin (r+1) → ℝ) (e : Fin (r+1) ≃ (Fin n ⊕ Fin n)) (z : ℝ),
          (∀ i, Λ i = quaternionicSpectrum μ u (e i) + z) → Antitone Λ →
          ∀ i : Fin r, 1 < Λ i.castSucc - Λ i.succ →
          ∃ θ, D.IsNeighbor δ θ ∧
            ∃ v ∈ θ.isotypic (inCoordinates (P := P.pairCoordinates)
              (ambientPresentation P K.linearlyReductive) X).coaction, (B.toForm v v).re < 0 := by
  intro g _ _ _ _ _ n _ B₁ _ _ _ P K hP hk
  letI := ambientPresentation P K.linearlyReductive
  intro D C c hc hreal hD X hX H hH η hχ hno δ μ hm hδ hμ
  obtain ⟨u,hu,hfac⟩ := quaternionic_angular_characters P K hP hk D C c hc hreal hD X hX H hH
    η hχ hno δ μ hm hδ hμ
  refine ⟨u,hu,?_⟩
  intro B hnd hpos r Λ e z hcΛ hΛ i hgap
  refine C.proposition92_quaternionic_of_inducing_spectrum (ambientPresentation P K.linearlyReductive)
    K.linearlyReductive hD hm K hP hk X hX hδ hμ η hχ hu (External.good_range.right P K hP hk)
    hno X B ?_ Λ e z hcΛ hΛ i hgap
  intro k
  obtain ⟨s,j,ho,hJ,hneg⟩ := hfac k
  exact ⟨s,j,ho,hJ,hneg B hnd hpos⟩

#print axioms proposition92_real
#print axioms proposition92_quaternionic
end ClassicalFPP.ABPTV
end

noncomputable section
open scoped Classical TensorProduct Matrix
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 460000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule SectionFour ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  (Γ : PairConjugation P) (J : HC.{0} R.pair) (τ : CompactType A)

variable [FiniteDimensional ℂ l] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- Complex case of Lemma 9.1 in real diagonal exponents. -/
theorem lemma91_complex
    (K : CompactRealization A) (hc : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hs : Simple J) (hn : H.toForm.Nondegenerate)
    (hp : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (F : Factor) (e : AdjointCoordinates R Γ J τ (fun i ↦ F.ν i / 2)) :
    ComplexAdjointSigns R J H τ F :=
  SphericalAdjointStatement.exponents R Γ J τ External.complex_spherical K hc H hs hn hp F e

#print axioms lemma91_complex
end ClassicalFPP.SectionNine
end
