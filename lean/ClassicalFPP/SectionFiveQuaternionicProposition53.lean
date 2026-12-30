import ClassicalFPP.SectionFiveQuaternionicResidualSelectedFamily
import ClassicalFPP.SectionFiveQuaternionicRetainedAmbientNeighbor

/-! Residual signs and the ambient compact neighbour in Proposition 5.3. -/

noncomputable section
open LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "v₀" => (⟨0, by simp⟩ : Ray)
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r

private local instance deformationDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

/-- The residual deformation and the original ambient compact neighbour
in Proposition 5.3. The identification with the selected ambient Levi
product is a separate assertion. -/
theorem quaternionic_proposition53_deformation
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ} (a : Weight p) (b : Weight q)
    (ha : Antitone a) (hb : Antitone b) (hab : zeroLength b ≤ zeroLength a)
    (F : QuaternionicDeformationParameters (retainedRank b (zeroLength a))
      (zeroLength a - retainedRank b (zeroLength a))
      (tailWeight b (retainedRank_bounds hb hab).2.2)) :
    let s := retainedRank b (zeroLength a)
    let m := zeroLength a - s
    let lam := tailWeight b (retainedRank_bounds hb hab).2.2
    ∃ δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s),
      (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
        (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ∧
      ∃ (σ : Fin s ⊕ Fin s)
        (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
        (W : QuaternionicSelectedDeformation s m lam F δ τ),
        ((∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
         (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)) ∧
        (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
          (originalQuaternionicCompactWeightEquiv (s + m) s
            (minusculeSignedWeight (.inl (⟨0,
                lt_of_lt_of_le (Nat.zero_lt_of_lt F.moving_nonempty.choose.isLt)
                  (Nat.le_add_right s m)⟩ : Fin (s + m))),
             minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ)) ∧
        (originalQuaternionicCompactWeightData (s + m) s).IsNeighbor δ τ ∧
        (let κ := productPointHom R[s + m] R[s]
            (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
         (∃ u : isotypic ((pointRepresentation δ.action).comp κ)
             ((pointRepresentation (quaternionicResidualOrdinaryStandardModule
               s m lam (F.exponentsAt 0)).coaction).comp κ),
           0 < (W.form v₀
             (W.quotient v₀ ⟨u, W.domain_contains_lowest v₀ u⟩)
             (W.quotient v₀ ⟨u, W.domain_contains_lowest v₀ u⟩)).re) ∧
         (∃ w : isotypic ((pointRepresentation τ.action).comp κ)
             ((pointRepresentation (W.selected v₀).coaction).comp κ),
           (W.form v₀ w w).re < 0)) ∧
        ∀ δX : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
          (originalQuaternionicCompactWeightData p q).IsHighestWeight δX
            (originalQuaternionicRowWeight p q a b) →
          ∃ τX : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
            (originalQuaternionicCompactWeightData p q).IsHighestWeight τX
              (originalQuaternionicCompactWeightEquiv p q
                (minusculeRowWeight (fun j ↦ (a j : ℂ)) +
                  minusculeSignedWeight (.inl (tailIndex (zeroLength_le a)
                    (⟨0,
                      lt_of_lt_of_le (Nat.zero_lt_of_lt F.moving_nonempty.choose.isLt)
                        (retainedRank_bounds hb hab).2.1⟩ : Fin (zeroLength a)))),
                 minusculeRowWeight (fun j ↦ (b j : ℂ)) +
                  minusculeSignedWeight (Sum.map
                    (tailIndex (retainedRank_bounds hb hab).2.2)
                    (tailIndex (retainedRank_bounds hb hab).2.2) σ))) ∧
              (originalQuaternionicCompactWeightData p q).IsNeighbor δX τX := by
  classical
  intro s m lam
  have h₅₂ := original_proposition52 a b ha hb hab
  have hs : 0 < s := Nat.zero_lt_of_lt F.moving_nonempty.choose.isLt
  refine h₅₂.2.2.2.2.2.2.2.2.elim fun δ hδ ↦ ?_
  refine (quaternionicResidualSelectedFamily (hQuaternionicKS := hQuaternionicKS) s m lam h₅₂.2.2.1 F hs δ hδ.1 hδ.2).elim
    fun σ hσ ↦ ?_
  refine hσ.elim fun τ hτ ↦ ?_
  let W := Classical.choice hτ.2.2.2
  refine ⟨δ, hδ.1, σ, τ, W, hτ.1, hτ.2.1, hτ.2.2.1, ?_, ?_⟩
  · exact quaternionicSelectedDeformation_signs
      (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates
      (productPointHom R[s + m] R[s]
        (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s]))
      (fun v ↦ quaternionicResidualOrdinaryStandardModule s m lam (F.exponentsAt v)) δ τ W.toSelectedCompactFamily
  · intro δX hδX
    cases p with
    | zero =>
      exact (lt_irrefl (0 : ℕ) (lt_of_lt_of_le hs
        ((retainedRank_bounds hb hab).2.1.trans (zeroLength_le a)))).elim
    | succ p =>
      cases q with
      | zero =>
        exact (lt_irrefl (0 : ℕ) (lt_of_lt_of_le hs (retainedRank_bounds hb hab).2.2)).elim
      | succ q =>
        exact quaternionic_retained_ambient_detecting_neighbor p q a b ha hb hab δX hδX hs σ hτ.1

end ClassicalFPP.SectionFive
