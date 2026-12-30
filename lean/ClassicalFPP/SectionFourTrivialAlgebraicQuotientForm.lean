import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.SectionFourTrivialOriginalCompactReferenceForms
import ClassicalFPP.RealPointHermitianPairForm
import ClassicalFPP.SectionThreePrescribedLongImage
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.InducedSesquilinear

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}

local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K₀" => compactSymplecticCoordinateAlgebra n
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "κ" => complexPointHom K₀
local notation:max "ρ" c:arg => (pointRepresentation c).comp κ

/-- The occurrence of the lowest compact type in the long image gives
a lowest-type vector on which the long operator is nonzero. -/
theorem original_longOperator_nonzero_on_lowest
    {X Y : Representations.{0} P} (A : X ⟶ Y) (δ : CompactType K₀)
    (hδ : δ.Occurs (Representations.intertwinerImage A).coaction) :
    ∃ u : isotypic (ρ δ.action) (ρ X.coaction), Representations.linearMap A u ≠ 0 := by
  let := δ.action
  let := X.coaction
  let := (Representations.intertwinerImage A).coaction
  let hκ := compactOriginalRealPoints_separating_family n
  let f := Representations.intertwinerToImage A
  let fC : Hom ℂ (ℂ ⊗[ℝ] K₀) X.V (Representations.intertwinerImage A).V :=
    Representations.toComoduleHom (Representations.morphism_intertwines f)
  obtain ⟨j, hj⟩ := hδ
  obtain ⟨i, hi⟩ := RationalComodule.postcompose_surjective
    (originalCompact_isLinearlyReductive_algebraic n) fC (Representations.intertwinerToImage_surjective A) j
  obtain ⟨v, hv⟩ : ∃ v, j v ≠ 0 := by
    by_contra! h
    exact hj (LinearMap.ext h)
  have hu : i v ∈ δ.isotypic X.coaction :=
    (le_iSup (fun f : Hom ℂ (ℂ ⊗[ℝ] K₀) (Fin δ.dim → ℂ) X.V ↦ LinearMap.range f.toLinearMap) i)
      ⟨v, rfl⟩
  refine ⟨⟨i v, (compactType_isotypic_eq_point_isotypic κ hκ δ X.coaction) ▸ hu⟩, ?_⟩
  intro hz
  apply hv
  have hi' : Representations.linearMap f (i v) = j v := DFunLike.congr_fun hi v
  rw [← hi']
  apply Subtype.ext
  exact hz

/-- The normalized form on the selected algebraic quotient, with the
given quotient map and its sign fixed on the lowest compact type. -/
theorem original_normalizedQuotientForm_of_mixed_pairing
    {X Y Q : Representations.{0} P} (hQ : Q.IsIrreducible)
    (A : X ⟶ Y) (q : X ⟶ Q) (hq : Function.Surjective (Representations.linearMap q))
    (E : Representations.intertwinerImage A ≅ Q)
    (hE : Representations.intertwinerToImage A ≫ E.hom = q)
    (δ : CompactType K₀)
    (hm : Module.finrank ℂ (Representation.IntertwiningMap (ρ δ.action) (ρ X.coaction)) = 1)
    (hδ : ∃ x : isotypic (ρ δ.action) (ρ X.coaction), Representations.linearMap A x ≠ 0)
    (B : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (hBK : ∀ k y x, B (ρ Y.coaction k y) (ρ X.coaction k x) = B y x)
    (hBL : ∀ (a : g₀) y x,
      B (Y.action ((1 : ℂ) ⊗ₜ[ℝ] a) y) x + B y (X.action ((1 : ℂ) ⊗ₜ[ℝ] a) x) = 0)
    (e : Representation.Equiv (ρ X.coaction) (ρ Y.coaction))
    (H₀ : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hs₀ : H₀.IsSymm)
    (hp₀ : ∀ x, x ≠ 0 → 0 < (H₀ x x).re)
    (he : ∀ x y, B (e x) y = H₀ x y) :
    ∃ H : Q.InvariantHermitianForm (originalSymplecticPairConjugation n),
      H.toForm.Nondegenerate ∧
      ∀ x : δ.isotypic X.coaction, x ≠ 0 →
        let u := Representations.linearMap q x.val
        0 < (H.toForm u u).re := by
  let hκ := compactOriginalRealPoints_separating_family n
  have hEi : Function.Injective (Representations.linearMap E.hom) := by
    apply Function.LeftInverse.injective (g := Representations.linearMap E.inv)
    intro v
    exact DFunLike.congr_fun (congrArg Representations.linearMap E.hom_inv_id) v
  have hker : (Representations.linearMap A).ker = (Representations.linearMap q).ker := by
    rw [← Representations.ker_intertwinerToImage, ← hE]
    ext v
    simp only [LinearMap.mem_ker, Representations.linearMap_comp, LinearMap.comp_apply]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hEi (h.trans (map_zero _).symm)⟩
  letI : IsIrreducible (ρ δ.action) := restriction_irreducible κ hκ δ.action δ.simple
  letI : IsSemisimpleRepresentation (ρ X.coaction) :=
    originalCompactRealPointRepresentation_semisimple n X.coaction
  obtain ⟨bδ, hsδ, hpδ, hiδ⟩ := exists_originalCompactInvariantPositiveForm δ.action
  obtain ⟨F, hF, hnd, hnorm, _⟩ := SectionThree.prescribedQuotientForm_of_algebraic_lowest_normalization
    κ A q hq hker (ρ δ.action) bδ hsδ hpδ hiδ B hB H₀ hs₀ e he
    (SectionThree.isSimpleModule_of_irreducible_pair Q κ hκ hQ)
    (fun k Z v ↦ Q.atPoint_action (κ k).ofConv Z v) hBK hBL hm hδ
  let H : Q.InvariantHermitianForm (originalSymplecticPairConjugation n) :=
    { toForm := F
      hermitian := hF.1
      lieInvariant := by
        intro X v w
        change F (Q.action X v) w = F v (-Q.action (complexificationConjugation g₀ X) w)
        have h := sesquilinear_envelopingAdjoint_of_real_invariance Q.action Q.action F hF.2.2
          (UniversalEnvelopingAlgebra.ι ℂ X) v w
        simpa only [complexEnvelopingAdjoint_ι, map_neg, LinearMap.neg_apply,
          UniversalEnvelopingAlgebra.lift_ι_apply] using h
      compactInvariant := by
        intro p v w
        exact hermitian_at_complexPoints_of_fixedPoints _ Q.coaction F
          κ hκ (fun k ↦ complexificationConjugation_fixed_realPoint k.ofConv) hF.2.1 p v w }
  refine ⟨H, hnd, ?_⟩
  intro x hx
  let x₀ : isotypic (ρ δ.action) (ρ X.coaction) :=
    ⟨x.val, (compactType_isotypic_eq_point_isotypic κ hκ δ X.coaction) ▸ x.property⟩
  change 0 < (F (Representations.linearMap q x₀.val) (Representations.linearMap q x₀.val)).re
  rw [hnorm x₀ x₀]
  exact hp₀ x.val (fun h ↦ hx (Subtype.ext h))

end ClassicalFPP.SectionFour
