import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.CompactSemisimple
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionFiveQuaternionicRationalSigns
import ClassicalFPP.SectionFiveResidualTransfer

/-! The residual signs on the algebraic selected quotient. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, by simp⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P}
  {S J : Ray → Representations.{0} P}

namespace CompactAction

variable [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Application of Theorem 3.12 to selected pair subquotients. No choice
of a family of normalized forms or of compatible subquotient maps is
required. -/
theorem residual_signs (C : CompactAction κ γ S)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hfixed : ∀ k, γ.coordinate.point (κ k) = κ k)
    (hreal : ∀ z, γ.lie z = complexificationConjugation g₀ z)
    (δ τ : CompactType A)
    (hm : Module.finrank ℂ ((typeAt κ δ).IntertwiningMap (compactAt κ (S o))) = 1)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hsub : ∀ t, Representations.IsSubquotient (J t) (S t))
    (ho : ∀ t, δ.Occurs (J t).coaction)
    (hH : ∀ t, ∃ H : (J t).InvariantHermitianForm γ, H.toForm.Nondegenerate)
    (B : (S o).V →ₗ⋆[ℂ] (S o).V →ₗ[ℂ] ℂ)
    (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hi : ∀ k x y, B (compactAt κ (S o) k x) (compactAt κ (S o) k y) = B x y)
    (Y : g₀) (u : isotypic (typeAt κ δ) (compactAt κ (S o)))
    (w : isotypic (typeAt κ τ) (compactAt κ (S o)))
    (hSym : ∀ x y, B (C.direction (1 ⊗ₜ[ℝ] Y) x) y = B x (C.direction (1 ⊗ₜ[ℝ] Y) y))
    (hne : B w.val (C.direction (1 ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    (d : ℕ) (hd : ∀ t, FiniteDimensional ℂ (isotypic (typeAt κ τ) (compactAt κ (J t))) ∧
      Module.finrank ℂ (isotypic (typeAt κ τ) (compactAt κ (J t))) = d) :
    SectionFive.ResidualSigns γ (J o) δ τ := by
  let ρ := compactAt κ (S o)
  let μ := typeAt κ δ
  let ν := typeAt κ τ
  let η := fun t ↦ compactAt κ (J t)
  let : IsSemisimpleRepresentation ρ :=
    restriction_semisimple_of_compactPoints κ hc (S o).coaction
  let : ∀ t, IsSemisimpleRepresentation (η t) :=
    fun t ↦ restriction_semisimple_of_compactPoints κ hc (J t).coaction
  let : IsIrreducible μ := restriction_irreducible κ hsep δ.action δ.simple
  let : IsIrreducible ν := restriction_irreducible κ hsep τ.action τ.simple
  have hoc (t : Ray) : Occurs μ (η t) :=
    (compactType_occurs_iff_point_occurs κ hsep δ _).mp (ho t)
  let Q (t : Ray) := Classical.choice
    (pair_quotient_domain κ hsep δ ρ (S t) (J t) (C.E t) (C.π t) (C.intertwines t)
      hm (hsub t) (ho t))
  choose F hF using hH
  choose H hl hnorm using fun t ↦
    normalized_pair_form κ hfixed μ ρ (Q t) hm (hoc t) B hs hp hi (F t) (hF t)
  obtain ⟨bμ, hsμ, hiμ, hpμ⟩ := exists_positive_invariant_form_of_compactPoints κ hc δ.action
  obtain ⟨bν, hsν, hiν, hpν⟩ := exists_positive_invariant_form_of_compactPoints κ hc τ.action
  have hpos (t : Ray) (v : isotypic μ ρ) (hv : v ≠ 0) :
      0 < ((H t).toForm ((Q t).q ⟨v, (Q t).contains v⟩) ((Q t).q ⟨v, (Q t).contains v⟩)).re := by
    rw [hnorm]
    exact hp v fun he ↦ hv (Subtype.ext he)
  obtain ⟨h₁, h₂⟩ := SectionThree.algebraic_compact_deformation_witnesses_of_constant_dimension
    ρ μ ν hm B hs hp hi bμ hsμ hpμ hiμ bν hsν hpν hiν
    (fun t ↦ lift ℂ (C.π t)) (C.π o).toLinearMap C.direction C.affine
    ((pointRepresentation P.adjoint).comp κ) η (fun t ↦ (J t).action)
    (fun t ↦ SectionThree.isSimpleModule_of_irreducible_pair (J t) κ hsep (hirr t))
    (fun t k X x ↦ Representations.atPoint_action (J t) (κ k).ofConv X x)
    (fun t ↦ (Q t).N) (fun t ↦ (Q t).q) (fun t ↦ (Q t).surj) hoc
    (fun t ↦ (Q t).contains) (fun t ↦ (Q t).stable) (fun t ↦ (Q t).intertwines)
    (fun t ↦ (H t).toForm) (fun t ↦ (H t).hermitian) hl
    (fun t ↦ form_at_real_points κ hfixed (H t)) (fun t ↦ form_adjoint hreal (H t))
    hpos Y u w hSym hne d hd
  obtain ⟨G, _, _, ⟨x, hx⟩, y, hy⟩ :=
    SectionFive.selectedQuotient_rationalSigns γ (J o) κ hsep hfixed δ τ ρ (Q o).N
      (Q o).q (Q o).contains (H o).toForm (H o).hermitian (hl o)
      (H o).lieInvariant (form_at_real_points κ hfixed (H o)) h₁ h₂
  exact ⟨G, x, y, mul_neg_of_pos_of_neg hx hy⟩

end CompactAction
end ClassicalFPP.SectionSix
