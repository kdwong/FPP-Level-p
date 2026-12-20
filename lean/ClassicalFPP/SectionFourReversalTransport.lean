import ClassicalFPP.SectionFourOriginalShiftedTransfer
import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.SectionFourReversalSites
import ClassicalFPP.SectionFourOriginalLowestNorm
import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.ExternalUnitarySignatures

/-! Transport along an isomorphism of the actual selected representations.
The reversal assertion is the supplied unitary reversal theorem. No equality
of infinitesimal characters is used to identify representations. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

private def pairIsoLinearEquiv {X Y : PairModule.{u} P} (e : X ≅ Y) : X.V ≃ₗ[ℂ] Y.V where
  toLinearMap := PairModule.linearMap e.hom
  invFun := PairModule.linearMap e.inv
  left_inv v := by
    have h := congrArg PairModule.linearMap e.hom_inv_id
    exact LinearMap.congr_fun h v
  right_inv v := by
    have h := congrArg PairModule.linearMap e.inv_hom_id
    exact LinearMap.congr_fun h v

private def pairMorphismComoduleHom {X Y : PairModule.{u} P} (f : X ⟶ Y) :
    letI := X.coaction
    letI := Y.coaction
    TauCeti.Comodule.Hom ℂ B X.V Y.V := by
  letI := X.coaction
  letI := Y.coaction
  exact ⟨PairModule.linearMap f, (PairModule.morphism_intertwines f).2.symm⟩

/-- Isomorphisms of the selected pair modules preserve occurrence of
every specified rational compact Levi type. -/
theorem leviType_occurs_pairIso_iff {X Y : PairModule.{u} P}
    (e : X ≅ Y) (τ : LeviCompactType B) :
    τ.Occurs X.coaction ↔ τ.Occurs Y.coaction := by
  have forward {X Y : PairModule.{u} P} (e : X ≅ Y)
      (hτ : τ.Occurs X.coaction) : τ.Occurs Y.coaction := by
    letI := τ.action
    letI := X.coaction
    letI := Y.coaction
    obtain ⟨f, hf⟩ := hτ
    refine ⟨(pairMorphismComoduleHom e.hom).comp f, ?_⟩
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    apply (pairIsoLinearEquiv e).injective
    change PairModule.linearMap e.hom (f.toLinearMap v) = _
    exact (LinearMap.congr_fun hz v).trans (map_zero _).symm
  exact ⟨forward e, forward e.symm⟩

/-- The image of the full compact isotypic space stays in that same
isotypic space under any morphism of pair modules. -/
theorem leviType_isotypic_map_le {X Y : PairModule.{u} P}
    (f : X ⟶ Y) (τ : LeviCompactType B) :
    (τ.isotypic X.coaction).map (PairModule.linearMap f) ≤ τ.isotypic Y.coaction := by
  letI := τ.action
  letI := X.coaction
  letI := Y.coaction
  rw [LeviCompactType.isotypic, Submodule.map_iSup]
  refine iSup_le fun h ↦ ?_
  apply le_iSup_of_le ((pairMorphismComoduleHom f).comp h)
  change (LinearMap.range h.toLinearMap).map (PairModule.linearMap f) ≤
    LinearMap.range ((PairModule.linearMap f).comp h.toLinearMap)
  rw [LinearMap.range_comp]

/-- Transport by a selected-module isomorphism identifies the complete
compact isotypic spaces, with every multiplicity retained. -/
theorem leviType_isotypic_pairIso {X Y : PairModule.{u} P}
    (e : X ≅ Y) (τ : LeviCompactType B) :
    (τ.isotypic X.coaction).map (PairModule.linearMap e.hom) =
      τ.isotypic Y.coaction := by
  apply le_antisymm (leviType_isotypic_map_le e.hom τ)
  intro v hv
  let w := PairModule.linearMap e.inv v
  have hw : w ∈ τ.isotypic X.coaction :=
    leviType_isotypic_map_le e.inv τ ⟨v, hv, rfl⟩
  exact ⟨w, hw, (pairIsoLinearEquiv e).apply_symm_apply v⟩

/-- The selected-module isomorphism restricts to a linear equivalence
on the entire isotypic space of each prescribed compact Levi type. -/
def leviType_isotypicEquiv {X Y : PairModule.{u} P}
    (e : X ≅ Y) (τ : LeviCompactType B) :
    τ.isotypic X.coaction ≃ₗ[ℂ] τ.isotypic Y.coaction where
  toFun v := ⟨PairModule.linearMap e.hom v,
    leviType_isotypic_map_le e.hom τ ⟨v, v.property, rfl⟩⟩
  invFun v := ⟨PairModule.linearMap e.inv v,
    leviType_isotypic_map_le e.inv τ ⟨v, v.property, rfl⟩⟩
  left_inv v := Subtype.ext ((pairIsoLinearEquiv e).symm_apply_apply v)
  right_inv v := Subtype.ext ((pairIsoLinearEquiv e).apply_symm_apply v)
  map_add' v w := Subtype.ext (map_add (PairModule.linearMap e.hom) (v : X.V) (w : X.V))
  map_smul' c v := Subtype.ext (map_smul (PairModule.linearMap e.hom) c (v : X.V))

/-- Pullback along the actual selected-module isomorphism preserves
opposite signs on two specified compact types, in both directions. -/
theorem leviType_opposite_signs_pairIso_iff {X Y : PairModule.{u} P}
    {γ : PairConjugation P} (e : X ≅ Y)
    (H : Y.InvariantHermitianForm γ) (τ σ : LeviCompactType B) :
    (∃ u : τ.isotypic X.coaction, ∃ v : σ.isotypic X.coaction,
      ((H.pullback e.hom).toForm u u).re *
        ((H.pullback e.hom).toForm v v).re < 0) ↔
    ∃ u : τ.isotypic Y.coaction, ∃ v : σ.isotypic Y.coaction,
      (H.toForm u u).re * (H.toForm v v).re < 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨leviType_isotypicEquiv e τ u, leviType_isotypicEquiv e σ v, h⟩
  · rintro ⟨u, v, h⟩
    let u₀ := (leviType_isotypicEquiv e τ).symm u
    let v₀ := (leviType_isotypicEquiv e σ).symm v
    refine ⟨u₀, v₀, ?_⟩
    change (H.toForm (PairModule.linearMap e.hom u₀) (PairModule.linearMap e.hom u₀)).re *
      (H.toForm (PairModule.linearMap e.hom v₀) (PairModule.linearMap e.hom v₀)).re < 0
    have hu : PairModule.linearMap e.hom u₀ = u :=
      congrArg Subtype.val ((leviType_isotypicEquiv e τ).apply_symm_apply u)
    have hv : PairModule.linearMap e.hom v₀ = v :=
      congrArg Subtype.val ((leviType_isotypicEquiv e σ).apply_symm_apply v)
    exact hu ▸ hv ▸ h

/-- Pullback along a selected-module isomorphism preserves
nondegeneracy of an invariant Hermitian form. -/
theorem invariantForm_pullback_pairIso_nondegenerate {X Y : PairModule.{u} P}
    {γ : PairConjugation P} (e : X ≅ Y)
    (H : Y.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate) :
    (H.pullback e.hom).toForm.Nondegenerate := by
  constructor
  · intro v hv
    apply (pairIsoLinearEquiv e).injective
    rw [map_zero]
    apply hH.1
    intro w
    obtain ⟨z, rfl⟩ := (pairIsoLinearEquiv e).surjective w
    exact hv z
  · intro v hv
    apply (pairIsoLinearEquiv e).injective
    rw [map_zero]
    apply hH.2
    intro w
    obtain ⟨z, rfl⟩ := (pairIsoLinearEquiv e).surjective w
    exact hv z

section Lowest

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A₀ g₀} {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} (C : BottomLayerCartan D Q)

/-- The lowest compact Levi types of isomorphic selected modules coincide,
for the original Cartan and original norm. -/
theorem leviLowest_pairIso_iff {X Y : PairModule.{u} Q.leviPair}
    (e : X ≅ Y) (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviLowest X τ ξ ↔ C.IsLeviLowest Y τ ξ := by
  have forward {X Y : PairModule.{u} Q.leviPair} (e : X ≅ Y)
      (h : C.IsLeviLowest X τ ξ) : C.IsLeviLowest Y τ ξ := by
    refine ⟨(leviType_occurs_pairIso_iff e τ).mp h.1, h.2.1, ?_⟩
    intro σ η hσ hη
    exact h.2.2 σ η ((leviType_occurs_pairIso_iff e σ).mpr hσ) hη
  exact ⟨forward e, forward e.symm⟩

end Lowest

section Unitary

variable {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {P₀ : AlgebraicPair (ℂ ⊗[ℝ] A₀) g} {p q : ℕ}
  (F : UnitarySignatureContext P₀ p q)

private theorem compactType_occurs_pairIso_iff
    {X Y : PairModule.{u} P₀} (e : X ≅ Y) (τ : CompactType A₀) :
    τ.Occurs X.coaction ↔ τ.Occurs Y.coaction := by
  exact leviType_occurs_pairIso_iff e ⟨τ.dim, τ.action, τ.simple⟩

/-- A selected unitary-module isomorphism preserves the prescribed
lowest compact types, including all ties of the compact norm. -/
theorem unitaryLowest_pairIso_iff {d d' : UnitaryBlockDatum p q}
    (e : F.representation d ≅ F.representation d') (μ : UnitaryWeight p q) :
    F.IsLowest d μ ↔ F.IsLowest d' μ := by
  have forward {d d' : UnitaryBlockDatum p q}
      (e : F.representation d ≅ F.representation d')
      (h : F.IsLowest d μ) : F.IsLowest d' μ := by
    obtain ⟨hμ, hocc, hmin⟩ := h
    refine ⟨hμ, (compactType_occurs_pairIso_iff e _).mp hocc, ?_⟩
    intro ν hν hνocc
    exact hmin ν hν ((compactType_occurs_pairIso_iff e _).mpr hνocc)
  exact ⟨forward e, forward e.symm⟩

/-- The unitary reversal theorem acts on the actual selected module.
The sole restriction on split exponents concerns the reversed block. -/
theorem permitted_reversal_lowest_in_same_module
    (hrev : F.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hx : ∀ i, (d.block k).exponent i ≠ 0)
    (hlow : F.IsLowest (d.reversed k) (d.reversed k).lowestWeight) :
    F.IsLowest d (d.reversed k).lowestWeight := by
  obtain ⟨e⟩ := (hrev d k hd hk).mpr hx
  exact (unitaryLowest_pairIso_iff F e _).mpr hlow

/-- A zero paired exponent prevents an isomorphism of these selected
representations; it does not prohibit zero exponents on other blocks. -/
theorem reversal_not_isomorphic_of_zero_exponent
    (hrev : F.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hx : ∃ i, (d.block k).exponent i = 0) :
    ¬ Nonempty (F.representation d ≅ F.representation (d.reversed k)) := by
  intro he
  obtain ⟨i, hi⟩ := hx
  exact ((hrev d k hd hk).mp he) i hi

end Unitary

end ClassicalFPP.SectionFour
