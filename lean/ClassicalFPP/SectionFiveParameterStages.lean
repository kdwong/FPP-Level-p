import ClassicalFPP.ExternalQuaternionicParameters

/-! Common signed coordinates for the fine Cartan and its singularizations. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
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

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalQuaternionicSymplecticCartanPair p q) V)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : X.IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest X.compactAction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)
local notation "I" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "v" => selectedCoordinates (I) h23 (originalQuaternionicFullWeightBasis p q)
local notation "c" => quaternionicContentCoordinates α β
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ
local notation "b" => originalQuaternionicFullWeightBasis p q
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "Z" => (I).selectedLevi h23

/-- Restore the half-sum and remove the fine Weyl permutation. -/
theorem fine_coordinates {R : QuaternionicParameterRelation} (hf : FineCharacterStatement R)
    (hr : ∀ i, ((b).repr ((Z).parameter + (Q).rhoU) i).im = 0) :
    ∃ f, R p q X.toGKModule f ∧ f.Rows (c) ∧ f.Spectrum (c) (v) := by
  obtain ⟨f, h, rows, ν, σ, he, hs⟩ := hf α β hα hβ i₀ (I) rfl (Z) hr
  refine ⟨f, h, rows, he.trans ?_⟩
  conv_rhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ Prod.ext (hs i).1.symm ?_
  change ν i = ((b).repr ((Z).parameter + (Q).rhoU) (σ i)).re - (c) (σ i)
  have add := congrArg (fun w : (Fin p ⊕ Fin q) →₀ ℂ ↦ (w (σ i)).re)
    (map_add (b).repr (Z).parameter (Q).rhoU)
  change ((b).repr ((Z).parameter + (Q).rhoU) (σ i)).re =
    ((b).repr (Z).parameter (σ i)).re + ((b).repr (Q).rhoU (σ i)).re at add
  rw [add, (hs i).2, (hs i).1]
  ring

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

include hα hβ in
private theorem cut_nonnegative (t : ℝ) (a : (C).h.root)
    (ha : 0 ≤ (a.1 (quaternionicFullCartanParameter ε hε (c))).re) :
    0 ≤ (a.1 (quaternionicFullCartanParameter ε hε
      (fun j ↦ if t ≤ (c) j then 1 else 0))).re := by
  have hx : a.1.toLinear ∈ symplecticCoordinateRoots (b) :=
    (originalQuaternionicFull_rootSystem_range p q) ▸ ⟨a, rfl⟩
  obtain ⟨i, j, _, he⟩ := hx
  have eval (d : Fin p ⊕ Fin q → ℝ) :
      a.1 (quaternionicFullCartanParameter ε hε d) =
      signedCoordinateVector (b) i (quaternionicFullCartanParameter ε hε d) -
      signedCoordinateVector (b) j (quaternionicFullCartanParameter ε hε d) :=
    DFunLike.congr_fun he _
  rw [eval] at ha ⊢
  cases i with
  | inl i | inr i =>
    cases j with
    | inl j | inr j =>
      simp only [signedCoordinateVector, Sum.elim_inl, Sum.elim_inr,
        LinearMap.neg_apply, Complex.sub_re, Complex.neg_re,
        originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re] at ha ⊢
      split_ifs <;> linarith [quaternionicContentCoordinates_pos hα hβ i,
        quaternionicContentCoordinates_pos hα hβ j]

theorem parameter_stages (hs : SingularizationStatement (P[p,q])) :
    QuaternionicStages α β hα hβ X (v) := by
  intro t _ d hp
  rw [quaternionicGradedParabolic_eq_fullRoot] at hp
  obtain ⟨B, _, _, Q', Z', e, hg, he⟩ := hs (I) (Z) (quaternionicFullCartanParameter ε hε d)
    (quaternionicDiagonalGrading_imaginary_compact ε hε d)
    (quaternionicFullCartan_root_grading_real ε hε d) (cut_nonnegative α β hα hβ t) hp
  exact ⟨B, _, _, Q', Z', e, hg, fun j ↦ congrArg (fun w ↦ ((b).repr w j).re) he⟩

end ClassicalFPP.SectionFive
