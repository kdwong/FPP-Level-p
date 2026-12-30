import ClassicalFPP.SectionFourActualUnitaryWitness
import ClassicalFPP.SectionFourActualUnitaryReversal
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionFourUnitaryReversalValidity
import ClassicalFPP.UnitaryBlockCharacters

noncomputable section
open CategoryTheory
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitarySignatureContext

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

private def unitaryLeviType (τ : CompactType A₀) : LeviCompactType (ℂ ⊗[ℝ] A₀) :=
  ⟨τ.dim, τ.action, τ.simple⟩

theorem isLowestOnModule_pairIso_iff {Y Y' : Representations.{u} P} (e : Y ≅ Y')
    (μ : UnitaryWeight p q) : F.IsLowestOnModule Y μ ↔ F.IsLowestOnModule Y' μ := by
  exact actualUnitary_lowest_pairIso_iff F e μ

theorem positiveOnModule_pullback_pairIso_iff {Y Y' : Representations.{u} P} (e : Y ≅ Y')
    (H : Y'.InvariantHermitianForm F.conjugation) (μ : UnitaryWeight p q) :
    F.PositiveOnModule Y (H.pullback e.hom) μ ↔ F.PositiveOnModule Y' H μ := by
  constructor
  · rintro ⟨hμ, hocc, hpos⟩
    let τ := unitaryLeviType (F.compactType μ hμ)
    let E := leviType_isotypicEquiv e τ
    refine ⟨hμ, (leviType_occurs_pairIso_iff e τ).mp hocc, ?_⟩
    intro v hv hv0
    let v' : τ.isotypic Y'.coaction := ⟨v, hv⟩
    let u := E.symm v'
    have hv' : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
    have hu : u ≠ 0 := fun h ↦ hv' (by rw [← E.apply_symm_apply v']; exact (congrArg E h).trans (map_zero E))
    have hp := hpos u u.property (fun h ↦ hu (Subtype.ext h))
    change 0 < (H.toForm (E u : Y'.V) (E u : Y'.V)).re at hp
    simpa only [u, E.apply_symm_apply] using hp
  · rintro ⟨hμ, hocc, hpos⟩
    let τ := unitaryLeviType (F.compactType μ hμ)
    let E := leviType_isotypicEquiv e τ
    refine ⟨hμ, (leviType_occurs_pairIso_iff e τ).mpr hocc, ?_⟩
    intro u hu hu0
    let u' : τ.isotypic Y.coaction := ⟨u, hu⟩
    have hu' : u' ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
    have hv : E u' ≠ 0 := fun h ↦ hu' (E.injective (h.trans (map_zero E).symm))
    exact hpos (E u') (E u').property (fun h ↦ hv (Subtype.ext h))

theorem negativeOnModule_pullback_pairIso_iff {Y Y' : Representations.{u} P} (e : Y ≅ Y')
    (H : Y'.InvariantHermitianForm F.conjugation) (μ : UnitaryWeight p q) :
    F.NegativeOnModule Y (H.pullback e.hom) μ ↔ F.NegativeOnModule Y' H μ := by
  constructor
  · rintro ⟨hμ, u, hu, hneg⟩
    let τ := unitaryLeviType (F.compactType μ hμ)
    let v := leviType_isotypicEquiv e τ ⟨u, hu⟩
    exact ⟨hμ, v, v.property, hneg⟩
  · rintro ⟨hμ, v, hv, hneg⟩
    let τ := unitaryLeviType (F.compactType μ hμ)
    let E := leviType_isotypicEquiv e τ
    let v' : τ.isotypic Y'.coaction := ⟨v, hv⟩
    let u := E.symm v'
    refine ⟨hμ, u, u.property, ?_⟩
    change (H.toForm (E u : Y'.V) (E u : Y'.V)).re < 0
    rwa [show E u = v' from E.apply_symm_apply v']

theorem directionalWitnessOnModule_pullback_pairIso_iff {Y Y' : Representations.{u} P}
    (e : Y ≅ Y') (H : Y'.InvariantHermitianForm F.conjugation) (μ : UnitaryWeight p q)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :
    F.DirectionalWitnessOnModule Y (H.pullback e.hom) μ ε i j ↔
      F.DirectionalWitnessOnModule Y' H μ ε i j :=
  and_congr_left' (F.negativeOnModule_pullback_pairIso_iff e H (μ.shift ε i j))

/-- The selected module with the reversed prescribed datum is isomorphic
to the actual factor exactly when all paired exponents on that block are nonzero. -/
theorem actualModule_reversal_pairIso_iff (Y : Representations.{u} P)
    (hrev : F.ParallelogramReversalStatement) (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram) (e : F.representation d ≅ Y) :
    Nonempty (F.representation (d.reversed k) ≅ Y) ↔ ∀ i, (d.block k).exponent i ≠ 0 := by
  constructor
  · rintro ⟨f⟩
    exact (hrev d k hd hk).mp ⟨e.trans f.symm⟩
  · intro hx
    obtain ⟨f⟩ := (hrev d k hd hk).mpr hx
    exact ⟨f.symm.trans e⟩

/-- The reversed prescribed lowest type occurs in the actual factor.
Positivity and each directional witness transport with the full isotypic spaces. -/
theorem actualModule_permitted_reversal (Y : Representations.{u} P)
    (H : Y.InvariantHermitianForm F.conjugation) (M : UnitaryMatrixCoordinates F)
    (hM : M.RealizesBlockData) (hrev : F.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (hx : ∀ i, (d.block k).exponent i ≠ 0)
    (e : F.representation d ≅ Y) :
    ∃ f : F.representation (d.reversed k) ≅ Y,
      F.IsLowestOnModule Y (d.reversed k).lowestWeight ∧
      (F.PositiveOn (d.reversed k) (H.pullback f.hom) (d.reversed k).lowestWeight ↔
        F.PositiveOnModule Y H (d.reversed k).lowestWeight) ∧
      (∀ ε i j, F.DirectionalWitness (d.reversed k) (H.pullback f.hom) ε i j ↔
        F.DirectionalWitnessOnModule Y H (d.reversed k).lowestWeight ε i j) := by
  obtain ⟨f⟩ := (F.actualModule_reversal_pairIso_iff Y hrev d k hd hk e).mpr hx
  have hvalid := SectionFour.unitaryDatum_reversed_isValid d k hd
  exact ⟨f, (F.isLowestOnModule_pairIso_iff f _).mp ((hM _ hvalid).1),
    F.positiveOnModule_pullback_pairIso_iff f H _,
    fun ε i j ↦ F.directionalWitnessOnModule_pullback_pairIso_iff f H _ ε i j⟩

end ClassicalFPP.UnitarySignatureContext
