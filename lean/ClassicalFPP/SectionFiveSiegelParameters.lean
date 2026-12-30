import AlgebraicFPP.Symplectic.SiegelStandard
import AlgebraicFPP.Symplectic.SiegelSelectionBySections
import AlgebraicFPP.Symplectic.UnitaryStandardBoundary
import AlgebraicFPP.Symplectic.SiegelRelativeSelection
import AlgebraicFPP.Symplectic.SiegelRecoverCharacter
import AlgebraicFPP.Symplectic.SiegelClassification
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.ExternalQuaternionicParameters
import ClassicalFPP.SectionFiveSiegelNormalization
import ClassicalFPP.SectionFourUnitaryBlockContent
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! The boundary inequalities on the actual selected Siegel datum. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

open UnitaryBlockDatum

section Blocks
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}

theorem CartanData.Describes.boundary {f : CartanData} {t ℓ h : ℝ} {d : UnitaryBlockDatum p q}
    (descr : f.Describes t d) (valid : d.IsValid) (win : f.Window ℓ h)
    {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F} (std : C.IsStandard)
    {H : (F.representation d).InvariantHermitianForm F.conjugation} (norm : F.Normalized d H)
    (excl : ∀ ε i j, F.NegativeOn d H (d.lowestWeight.shift ε i j) →
      (d.block (if ε = .plus then d.bottomBlock j else d.topBlock i)).content - t ≤ 1) :
    f.Boundary ℓ h := by
  have pair (k) (l : d.Pairs k) :
      ((d.block k).content - t, (d.block k).exponent l) ∈ f.pairs :=
    (descr.1 _).mpr ⟨k, l, (sub_add_cancel _ _).symm, rfl⟩
  have avoid : d.AvoidsGap (ℓ + t) (h + t) := by
    refine ⟨by linarith [win.2.1], fun x hx ↦ ?_⟩
    have aux : ∃ z ∈ f.cartan, z.1 + z.2 = x - t := by
      rcases hx with ⟨k, ⟨l, rfl | rfl⟩ | ⟨ne, rfl⟩⟩
      · exact ⟨_, (f.mem_cartan (pair k l)).1, by dsimp; ring⟩
      · exact ⟨_, (f.mem_cartan (pair k l)).2, by dsimp; ring⟩
      exact ⟨(_, 0), Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map.mpr ⟨_, descr.2 k ne, rfl⟩)))), add_zero _⟩
    obtain ⟨z, hz, he⟩ := aux
    have hw := win.2.2 _ hz
    rw [he] at hw
    rcases hw with lo | hi
    · exact .inl (by linarith [(abs_le.mp lo).2])
    rcases le_abs.mp hi with ge | le
    · exact .inr (by linarith)
    · exact .inl (by linarith [win.1, win.2.1])
  intro safe z hz
  have hs (k) (hk : Paired (d.block k)) (hu : (d.block k).content ≤ 1 + t) :
      (d.block k).content ≤ ℓ + t := by
    have hl := safe _ (pair k ⟨0, lt_min hk.1 hk.2⟩) (by dsimp; linarith)
    exact sub_le_iff_le_add.mp hl
  obtain ⟨k, l, hk, hl⟩ := (descr.1 _).mp hz
  have e := UnitarySignatureContext.two_sided_boundary_of_standard std valid norm avoid
    (1 + t) (by linarith [win.1, win.2.1]) hs
    (fun ε i j hw ↦ sub_le_iff_le_add.mp (excl ε i j hw)) k l
  rw [hk, hl] at e
  exact ⟨fun hu hh ↦ by linarith [e.1 (by linarith) (by linarith)],
    fun hh ↦ by linarith [e.2 (by linarith)]⟩

private theorem lowered_site (α : Weight p) (β : Weight q) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :
    content (sites α β) (if ε = .plus then site β j else site α i) =
      (d.block (if ε = .plus then d.bottomBlock j else d.topBlock i)).content -
        ((p : ℝ) + q + 1) / 2 := by
  split
  · exact SiegelBlocks.coordinate α β hd he (.inr j)
  · exact SiegelBlocks.coordinate α β hd he (.inl i)

end Blocks

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "A" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
private local instance : CommRing A := inferInstance
private local instance : HopfAlgebra ℂ A := inferInstance
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "L" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "Γ" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀
local notation "χ" => (Q).determinantPairCharacter
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z" => (I).selectedLevi h23
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X μ hX hlow hμ h23
local notation "ν" => quaternionicUnitaryWeight α β
local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "C₀" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "I₀" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z₀" => (C₀).selectedAtFineParameter (I₀) h23
local notation "b₀" => originalQuaternionicFullWeightBasis p q
local notation "c" => quaternionicContentCoordinates α β

include hα hβ hX hlow hμ h23 i₀ in
/-- The determinant twist translates the centre by (p+q+1)/2. Its
pullback along the actual pair isomorphism preserves both signs. -/
theorem siegel_boundary
    (hu : SiegelStandard p q)
    (hr : ∀ i, ((b₀).repr ((Z₀).parameter + (R).rhoU) i).im = 0)
    {f : CartanData} (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b₀).repr ((Z₀).parameter + (R).rhoU) i).re))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X)
    (hH : H.Nondegenerate) (hn : ¬IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X))
    {ℓ h : ℝ} (win : f.Window ℓ h) : f.Boundary ℓ h := by
  obtain ⟨b, K, hb, he, pos⟩ := siegel_normalization α β hα hβ X μ hX hlow hμ h23 i₀ H hH hn
  have hk : K.toForm.Nondegenerate := he.symm ▸ hb
  have low := siegel_lowest α β hα hβ X μ hX hlow hμ h23 i₀
  obtain ⟨d,hd,hw,hchar,desc⟩ := Contents.recover_unitary_blocks α β hα hβ i₀
    (Z₀).parameter hr rows spec
  obtain ⟨F,hγ,std⟩ := hu α β hα hβ i₀
  have selection := siegel_selection_of_subquotients α β hα hβ i₀ F hγ std
  have compact : ∀ w hw, (compactUnitaryFactorCoordinates p q).HasHighestWeight
      (F.compactType w hw) w := std.1.1
  obtain ⟨e⟩ := selection d hd hw (Z₀).inducing (Z).inducing (T)
      ⟨correspondingLeviDatum_mem_packet (Z₀), (Z₀).lowestType, (Z₀).lowestWeight,
        (Z₀).lowest, (Z₀).weight_shift⟩ ⟨(Z₀).parameter,(Z₀).character,hchar⟩
      (siegel_selected_relative α β hα hβ X μ hX hlow hμ h23 i₀)
      (Z).irreducible
      (quaternionicSiegel_determinant_twist_iso p q α β hα hβ i₀ (Z).inducing)
      (quaternionicSelectedTwistedSiegelModule_irreducible α β hα hβ i₀ X μ hX hlow hμ h23)
      ⟨K,hk⟩ (by rw [hw]; exact ⟨_,low⟩)
  let B : (Y).InvariantHermitianForm F.conjugation := hγ.symm ▸ K
  have cast {a a' : PairConjugation (originalQuaternionicSiegelPair p q)}
      (e : a = a') (G : (Y).InvariantHermitianForm a') :
      (e.symm ▸ G : (Y).InvariantHermitianForm a).toForm = G.toForm := by cases e; rfl
  have eb : B.toForm = K.toForm := cast hγ K
  have hlow' := (std.2.2 d hd).1
  have hp : F.PositiveOnModule (Y) B (ν) := by
    have ho := (F.isLowestOnModule_pairIso_iff e d.lowestWeight).mp hlow'
    rw [hw] at ho
    obtain ⟨ht, ht', _⟩ := ho
    exact ⟨ht, ht', fun x hx hne ↦ by rw [eb]; exact pos _ (compact _ _) x hx hne⟩
  have norm : F.Normalized d (B.pullback e.hom) := by
    refine ⟨invariantForm_pullback_pairIso_nondegenerate e B (eb.symm ▸ hk), hlow', ?_⟩
    exact (F.positiveOnModule_pullback_pairIso_iff e B _).mpr (hw.symm ▸ hp)
  apply desc.boundary hd win std norm
  intro ε i j w
  rw [SiegelBlocks.offset, ← lowered_site α β hd hw ε i j]
  apply le_of_not_gt
  intro hc
  have neg := (F.negativeOnModule_pullback_pairIso_iff e B (d.lowestWeight.shift ε i j)).mp w
  rw [hw] at neg
  apply hn
  cases p with
  | zero => exact Fin.elim0 i
  | succ p =>
    cases q with
    | zero => exact Fin.elim0 j
    | succ q =>
      exact quaternionicSiegel_unitary_negative_transfer p q α β hα hβ i₀ X
        (quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ) h23 α β hα hβ
        ⟨_, low⟩ H hH b hb F compact B (fun x y ↦ congrArg (fun f ↦ f x y) (eb.trans he))
        ε i j hp neg hc

end ClassicalFPP.SectionFive
