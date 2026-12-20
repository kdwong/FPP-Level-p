import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.SectionThreeTerminalTransfer

noncomputable section

open LieAlgebra Module
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP

universe u w

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}

/-- The ambient lowest type and the hypotheses for applying Theorem 2.3.
All representation-theoretic conclusions are supplied by the theorem. -/
structure BottomLayerInput (C : BottomLayerCartan D Q) (X : HCModule P V) where
  lowestType : CompactType A₀
  weight : C.Weight
  lambdaA : C.Weight
  irreducible : X.IsIrreducible
  lowest : D.IsLowest X.compactAction lowestType
  highest : D.IsHighestWeight lowestType weight
  dominant : C.compactDominant weight
  projection : C.IsLambdaA weight lambdaA
  contains : C.ContainsLambdaAParabolic lambdaA

namespace BottomLayerInput

variable {C : BottomLayerCartan D Q} {X : HCModule P V}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- The Levi datum supplied by the lowest-type correspondence. -/
def selectedLevi : CorrespondingLeviDatum C X I.weight I.lambdaA :=
  (h23.1 B V X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose

theorem selectedLevi_hermiticity : (I.selectedLevi h23).HermiticityPreserved :=
  (h23.1 B V X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose_spec.1

theorem selectedLevi_signatures : (I.selectedLevi h23).HasBottomLayerSignatures :=
  (h23.1 B V X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose_spec.2.1

/-- Transfer two opposite signs from the prescribed lowest type and a
shifted type of the selected Levi module. The maps and their common
normalization come from Theorem 2.3. -/
theorem first_level_indefinite
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (τ : CompactType A₀) (Δ : C.Weight)
    (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight + Δ))
    (hdom : C.compactDominant (I.weight + Δ))
    (hτweight : D.IsHighestWeight τ (I.weight + Δ))
    (hneighbor : D.IsNeighbor I.lowestType τ)
    (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction) (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  obtain ⟨c, hcnz, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨iU, _⟩ := (comparison (I.selectedLevi h23).lowestType 0 (I.selectedLevi h23).lowest.1
    (by simpa only [add_zero] using (I.selectedLevi h23).lowest.2.1)
    (by simpa only [add_zero] using I.dominant)).2 I.lowestType
    (by simpa only [add_zero] using I.highest)
  obtain ⟨iT, _⟩ := (comparison σ Δ hσ hσweight hdom).2 τ hτweight
  let x : V := (iU.map u).val
  let y : V := (iT.map v).val
  have hx : x ∈ X.firstNoncompactLevel D :=
    X.isotypic_le_firstNoncompactLevel D I.lowest (Or.inl rfl) (iU.map u).property
  have hy : y ∈ X.firstNoncompactLevel D :=
    X.isotypic_le_firstNoncompactLevel D I.lowest (Or.inr hneighbor) (iT.map v).property
  have hdiagX : (H.toForm x x).re = c * (b.toForm u u).re := by
    change (H.toForm (iU.map u : V) (iU.map u : V)).re = _
    rw [iU.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiagY : (H.toForm y y).re = c * (b.toForm v v).re := by
    change (H.toForm (iT.map v : V) (iT.map v : V)).re = _
    rw [iT.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hxy : (H.toForm x x).re * (H.toForm y y).re < 0 := by
    rw [hdiagX, hdiagY, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hcnz) hopposite
  rcases (mul_neg_iff.mp hxy) with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact ⟨x, hx, y, hy, hp, hn⟩
  · exact ⟨y, hy, x, hx, hp, hn⟩

end BottomLayerInput

/-- A lowest space and a specified shifted space in a Levi factor,
identified with subspaces of the Levi representation selected by
Theorem 2.3. The two restrictions of the Levi form have a common scale. -/
structure LeviFactorRestriction {C : BottomLayerCartan D Q} {X : HCModule P V}
    (I : BottomLayerInput C X) (h23 : Theorem23Statement P)
    (b : (I.selectedLevi h23).LeviForm) {W : Type w} [AddCommGroup W] [Module ℂ W]
    (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (U T : Submodule ℂ W) where
  shift : C.Weight
  leviType : LeviCompactType B
  ambientType : CompactType A₀
  occurs : leviType.Occurs (I.selectedLevi h23).inducing.coaction
  leviWeight : C.IsLeviHighestWeight leviType ((I.selectedLevi h23).lowestWeight + shift)
  dominant : C.compactDominant (I.weight + shift)
  ambientWeight : D.IsHighestWeight ambientType (I.weight + shift)
  neighbor : D.IsNeighbor I.lowestType ambientType
  lowestMap : U →ₗ[ℂ] (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction
  shiftedMap : T →ₗ[ℂ] leviType.isotypic (I.selectedLevi h23).inducing.coaction
  scale : ℝ
  scale_ne : scale ≠ 0
  lowestForm : ∀ u : U, (b.toForm (lowestMap u) (lowestMap u)).re = scale * (H u u).re
  shiftedForm : ∀ v : T, (b.toForm (shiftedMap v) (shiftedMap v)).re = scale * (H v v).re

theorem LeviFactorRestriction.first_level_indefinite
    {C : BottomLayerCartan D Q} {X : HCModule P V} {I : BottomLayerInput C X}
    {h23 : Theorem23Statement P} {b : (I.selectedLevi h23).LeviForm}
    {W : Type w} [AddCommGroup W] [Module ℂ W] {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {U T : Submodule ℂ W} (R : LeviFactorRestriction I h23 b H U T)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (u : U) (v : T) (hu : 0 < (H u u).re) (hv : (H v v).re < 0) :
    IndefiniteOn HX.toForm (X.firstNoncompactLevel D) := by
  refine I.first_level_indefinite h23 HX hHX b hb R.leviType R.ambientType R.shift R.occurs
    R.leviWeight R.dominant R.ambientWeight R.neighbor (R.lowestMap u) (R.shiftedMap v) ?_
  rw [R.lowestForm, R.shiftedForm, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr R.scale_ne) (mul_neg_of_pos_of_neg hu hv)

namespace UnitarySignatureContext

variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P' : AlgebraicPair (ℂ ⊗[ℝ] A) g} {p q : ℕ} (F : UnitarySignatureContext P' p q)
  {C : BottomLayerCartan D Q} {X : HCModule P V} (I : BottomLayerInput C X)
  (h23 : Theorem23Statement P) (b : (I.selectedLevi h23).LeviForm)

/-- First-level positivity excludes each unitary directional witness
whose two types are identified inside the selected Levi module. -/
theorem no_directional_witness_of_theorem23
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (restriction : F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ)) :
    ¬ F.DirectionalWitness d H ε i j := by
  intro hw
  obtain ⟨hτ, v, hv, hnegative⟩ := hw.1
  obtain ⟨hμ, hocc, hpositive⟩ := hpos
  let U := F.weightSpace d d.lowestWeight hμ
  let _ : Nontrivial U := (F.compactType d.lowestWeight hμ).isotypic_nontrivial_of_occurs
    (F.representation d).coaction hocc
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hu0 : u.val ≠ 0 := fun hz ↦ hu (Subtype.ext hz)
  obtain ⟨_, _, w, hwmem, _, hwneg⟩ := (restriction hw hμ hτ).first_level_indefinite
    HX hHX hb u ⟨v, hv⟩ (hpositive u.val u.property hu0) hnegative
  have hw0 : w ≠ 0 := by
    intro hz
    subst w
    simp at hwneg
  exact lt_asymm (hXpos w hwmem hw0) hwneg

/-- The signed step bound used in Lemma 3.5, from Theorems 3.1 and 2.3
and the identifications of the indicated types in the selected Levi. -/
theorem spectral_steps_le_one_of_theorem23
    (M : UnitaryMatrixCoordinates F) (hM : M.IsStandard)
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P')
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (restriction : ∀ ε i j, F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ))
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 :=
  F.spectral_steps_le_one_of_no_directional_witness (h31 F M hM).1
    d H hd hchain hH (hM.2.2 d hd).1 hpos
    (fun ε i j ↦ F.no_directional_witness_of_theorem23 I h23 b d H HX hHX hb hpos hXpos
      ε i j (restriction ε i j)) s hs hspectrum

end UnitarySignatureContext

namespace SectionThree

variable {C : BottomLayerCartan D Q} {X : HCModule P V}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- A fundamental unitary chain in the chosen Levi, with a sorted
enumeration of its signed spectrum and the transfer hypotheses of
Lemma 3.5. Different chains can have different unitary signatures. -/
structure TerminalUnitaryChain (b : (I.selectedLevi h23).LeviForm)
    {n : ℕ} (s : Fin (n + 1) → ℝ) where
  coord : Type u
  [commRing : CommRing coord]
  [hopf : HopfAlgebra ℝ coord]
  lie : Type u
  [lieRing : LieRing lie]
  [lieAlgebra : LieAlgebra ℂ lie]
  pair : AlgebraicPair (ℂ ⊗[ℝ] coord) lie
  p : ℕ
  q : ℕ
  context : UnitarySignatureContext pair p q
  coordinates : UnitaryMatrixCoordinates context
  standard : coordinates.IsStandard
  theorems : StandardUnitaryTheorem31Statement (p := p) (q := q) pair
  datum : UnitaryBlockDatum p q
  valid : datum.IsValid
  fundamental : datum.IsFundamental
  form : (context.representation datum).InvariantHermitianForm context.conjugation
  nondegenerate : form.toForm.Nondegenerate
  positive : context.PositiveOn datum form datum.lowestWeight
  sorted : Monotone s
  spectrum : ∀ x, x ∈ datum.spectrum ↔ ∃ i, s i = x
  restriction : ∀ ε i j, context.DirectionalWitness datum form ε i j → ∀ hμ hτ,
    LeviFactorRestriction I h23 b form.toForm (context.weightSpace datum datum.lowestWeight hμ)
      (context.weightSpace datum (datum.lowestWeight.shift ε i j) hτ)

theorem TerminalUnitaryChain.steps_le_one {b : (I.selectedLevi h23).LeviForm} {n : ℕ}
    {s : Fin (n + 1) → ℝ} (T : TerminalUnitaryChain I h23 b s)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate)
    (hb : b.toForm.Nondegenerate) (hXpos : HX.PositiveOnFirstNoncompactLevel D) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 := by
  let _ := T.commRing
  let _ := T.hopf
  let _ := T.lieRing
  let _ := T.lieAlgebra
  exact T.context.spectral_steps_le_one_of_theorem23 I h23 b T.coordinates T.standard T.theorems
    T.datum T.form T.valid T.fundamental T.nondegenerate HX hHX hb T.positive hXpos
    T.restriction s T.sorted T.spectrum

/-- The selected good-range realization obtained from Theorem 2.3. -/
theorem good_range_realization_of_theorem23
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hgood : ∀ β, 0 < Q.shiftedPairing (I.selectedLevi h23).parameter β) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization :=
  (I.selectedLevi h23).toSelectedCohomologicalDatum.good_range_realization I.irreducible hIrred hgood

/-- Lemma 3.4 in types B, C and D, using the Levi selected by Theorem 2.3. -/
theorem separated_classical_realization_of_theorem23 {κ : Type w} [Fintype κ]
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi h23).parameter κ)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hsegment : S.segment.Nonempty) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.basis.repr ((I.selectedLevi h23).parameter + Q.rhoU) i).re)
    (hlow : ∀ j ∉ S.segment, |(S.basis.repr ((I.selectedLevi h23).parameter + Q.rhoU) j).re| ≤ ℓ) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization :=
  (I.selectedLevi h23).toSelectedCohomologicalDatum.separated_classical_realization S I.irreducible hIrred
    hsegment hh hlh hhigh hlow

/-- Lemma 3.4 in type A, using the Levi selected by Theorem 2.3. -/
theorem separated_typeA_realization_of_theorem23 {κ : Type w} [Fintype κ]
    (S : TypeASegmentCoordinates Q (I.selectedLevi h23).parameter κ)
    (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (hsegment : S.segment.Nonempty) {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ S.segment, h ≤ (S.weight i).re)
    (hlow : ∀ j ∉ S.segment, (S.weight j).re ≤ ℓ) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization :=
  (I.selectedLevi h23).toSelectedCohomologicalDatum.separated_typeA_realization S I.irreducible hIrred
    hsegment hlh hhigh hlow

/-- The type B realization in Lemma 3.5 from Theorem 2.3 and the
signed steps supplied by the unitary transfer. -/
theorem terminal_typeB_realization_of_theorem23 {r : ℕ}
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi h23).parameter (Fin (r + 1)))
    (hfull : S.segment = Set.univ) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (a : Fin (r + 1) → ℝ) (ha : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {ι : Type*} (size : ι → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr ((I.selectedLevi h23).parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (chain : ∀ i, TerminalUnitaryChain I h23 b (s i)) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization :=
  (I.selectedLevi h23).toSelectedCohomologicalDatum.terminal_typeB_realization S hfull I.irreducible hIrred
    a ha hterminal size s coordinate hcover hsigned habs hmean
    (fun i ↦ (chain i).steps_le_one I h23 HX hHX hb hXpos)

/-- The type D realization in Lemma 3.5 from Theorem 2.3 and the
signed steps supplied by the unitary transfer. -/
theorem terminal_typeD_realization_of_theorem23 {r : ℕ}
    (S : ClassicalSegmentCoordinates Q (I.selectedLevi h23).parameter (Fin (r + 2)))
    (hfull : S.segment = Set.univ) (hIrred : GoodRangeInductionIrreducibilityStatement Q)
    (HX : X.InvariantHermitianForm) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (a : Fin (r + 2) → ℝ) (ha : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    {ι : Type*} (size : ι → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (S.basis.repr ((I.selectedLevi h23).parameter + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (chain : ∀ i, TerminalUnitaryChain I h23 b (s i)) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization :=
  (I.selectedLevi h23).toSelectedCohomologicalDatum.terminal_typeD_realization S hfull I.irreducible hIrred
    a ha hnonzero hterminal size s coordinate hcoordinate hcover hsigned habs hmean
    (fun i ↦ (chain i).steps_le_one I h23 HX hHX hb hXpos)

end SectionThree
end ClassicalFPP
