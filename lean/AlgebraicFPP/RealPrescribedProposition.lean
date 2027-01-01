import SharedGK.Modules.Basic
import AlgebraicFPP.GeneralLinearProposition
import AlgebraicFPP.DeterminantSigns

/-! Proposition 9.2 for the prescribed orthogonal type, including partitions
whose first column has length greater than half the dimension. -/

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

/-- For every admissible partition μ, use its short representative ν in
the inducing spectrum. Both signs concern the original module with its
given form, and the negative type neighbors μ itself. -/
theorem proposition92_real_prescribed :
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
      ∀ (δ : CompactType A₂) (μ : Fin N → ℕ) (hm : Admissible N μ),
      ∀ (hl : E.IsLowest (Representations.coaction (P := P.pairCoordinates)
        (R := E₀) X.obj) δ)
        (hδ : E.IsHighestWeight δ (weight L.q (TypeC.row (restrictRow (by omega : m+1 ≤ N) μ))))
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
        ∃ ν, (ν = μ ∨ ν = complement μ) ∧ column ν 1 ≤ m+1 ∧
        ∃ (hν : Admissible N ν) (u : Fin (N - column ν 2) → ℝ),
        L.HasInducingSpectrum hE hn hN hν ha K hP hk X u ∧
        ∀ {r : ℕ} (Λ : Fin (r+1) → ℝ)
          (e : Fin (r+1) ≃ (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1))) (c : ℝ),
          (∀ i, Λ i = realSpectrum hN hν u (e i) + c) → Antitone Λ →
          ∀ i : Fin r, 1 < Λ i.castSucc - Λ i.succ →
          ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
            ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (B.toForm v v).re < 0 := by
  intro g _ _ _ _ _ m odd hn N hN A₂ _ _ _ P K hP hk D C d hD ht hs hd
  obtain ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,hf⟩ :=
    proposition92_real hn hN P K hP hk D C d hD ht hs hd
  refine ⟨A₁,l,W,hA,hB,hl,ha,hw,hm,S,R,σ,T,ι,Γ,hdet,he,hbr,hiso,hk',hΓ,hi,hr,hp,?_⟩
  intro E L hE F hc hγ hC X hX H hH η hχ hno δ μ hμ hlo hδ Z f hZ hLie hcover hocc B hnd hpos
  have hle : m+1 ≤ N := by omega
  have step := hf L hE F hc hγ hC X hX H hH η hχ hno δ
  by_cases hs' : column μ 1 ≤ m+1
  · rw [← planeRow_restrictRow hN hle hμ hs'] at hδ
    exact ⟨μ,Or.inl rfl,hs',hμ,step μ hμ hs' hlo hδ Z f hZ hLie hcover hocc B hnd hpos⟩
  have hc' : column (complement μ) 1 ≤ m+1 := by
    rw [hμ.complement_column]
    have : odd.toNat ≤ 1 := by cases odd <;> decide
    omega
  rw [← restrict_complement hle hμ,← planeRow_restrictRow hN hle hμ.complemented hc'] at hδ
  have hd' (k) : F.cover.cosets.det (R.conjugatedPoint F.conjugation k) =
      F.cover.cosets.det k := by
    rcases F.cover.cosets.either k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [F.subgroup,F.cover.cosets.positive,F.cover.cosets.positive]
    · rw [map_mul,F.subgroup,F.reflection,map_mul,map_mul,F.cover.cosets.positive,
        F.cover.cosets.positive]
  have h2 (k) : T.det k * T.det k = 1 := by
    rw [F.determinant]
    rcases F.cover.cosets.signs k with h|h <;> simp [h]
  obtain ⟨Y,b,hY,hb,hy,D',t,hn',ht'⟩ :=
    ReflectionPair.determinant_form (P := P.pairCoordinates)
      (R := ambientPresentation P K.linearlyReductive) R F.cover X Z hZ f hLie hcover
      F.conjugation hd' B hnd
  obtain ⟨ho,hpos',back⟩ := determinant_signs R T hμ F.exhaustive h2 Y Z D' B
    ⟨t.e,fun k v ↦ by rw [F.determinant]; exact t.relation k v⟩ ht' hpos
  obtain ⟨u,hu,hsig⟩ :=
    step _ hμ.complemented hc' hlo hδ Y b hY hb hy ho D' hn' hpos'
  refine ⟨complement μ,Or.inr rfl,hc',hμ.complemented,u,hu,?_⟩
  intro r Λ e c hcΛ hΛ i hgap
  exact back (hsig Λ e c hcΛ hΛ i hgap)

end ClassicalFPP.ABPTV
