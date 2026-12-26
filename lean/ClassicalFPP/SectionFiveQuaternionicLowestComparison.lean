import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeLowestFrobenius
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveExchangeComplementCartan
import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes

/-! Comparison of an exchange coefficient with the extremal coefficient
of the lowest compact type. -/

noncomputable section
open LieAlgebra Representation Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators DirectSum

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance comparisonFibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 6500000 in
/-- The complement acts on the image of the bottom exchange type with
the sum of the complementary weights. Every nonzero independent-line
coefficient is the projection of a suitably normalized embedding. -/
theorem exchangeLowestCoefficient_lift (n : ℕ)
    (lam : Weight (n + 1)) (f : Fin 2 ↪ Fin (n + 1))
    (lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (F₀ : (Fin lowestNegativeType.dim → ℂ) →ₗ[ℂ] (⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(lam j) (ℂ × ℂ)))
    (hLineF : ∀ (i : Fin (n + 1)) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (v : Fin lowestNegativeType.dim → ℂ),
      F₀ (quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
          (minusculeLineLieHom i X) v) =
        quaternionicSymmetricTensorFactorLieAction lam i X (F₀ v))
    (hsum : exchangePlaneComplementTotal f =
      ∑ k : ExchangePlaneComplement f, (minusculeDiagonal (Pi.single k.val (1 : ℂ))).val)
    (hFrame :
      ∃ v₀ w : Fin lowestNegativeType.dim → ℂ,
        v₀ ≠ 0 ∧
        (∀ x y : ℂ, quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
          (exchangePlaneLeviLieHom f (exchangeH x y, 0)) v₀ =
            ((max (lam (f 0)) (lam (f 1)) : ℕ) * (x : ℂ) +
              (min (lam (f 0)) (lam (f 1)) : ℕ) * (y : ℂ)) • v₀) ∧
        quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
          (exchangePlaneLeviLieHom f (exchangeE 0, 0)) v₀ = 0 ∧
        quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
          (exchangePlaneLeviLieHom f (exchangeE 1, 0)) v₀ = 0 ∧
        (∀ (K : Submodule ℂ (Fin lowestNegativeType.dim → ℂ)),
          (∀ (X : exchangeLie) z, z ∈ K →
            quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
              (exchangePlaneLeviLieHom f (X, 0)) z ∈ K) → v₀ ∈ K → w ∈ K) ∧
        (∀ k : Fin (n + 1), quaternionicCompactMatrixAction (n + 1) lowestNegativeType.action
          (minusculeDiagonal (Pi.single k (1 : ℂ))).val w = (lam k : ℂ) • w) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          F₀ w =
            c • quaternionicResidualCoefficientHighest lam) :
    let s := n + 1
    let exchangeFibreCartan (e : Fin 2 ↪ Fin s) :=
      ∑ j : ExchangePlaneComplement e,
        (quaternionicSymmetricTensorFactorLieAction lam j.val (TauCeti.slFinTwoBasis ℂ 2))
    let project := exchangeCoefficientPairProjection lam f
    let IsTop (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
      exchangeFibreCartan f z = ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) • z
    let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let ν : Weight 2 := fun k ↦ lam (f k)
    let W₂ := ⨂[ℂ] k : Fin 2, Sym[ℂ]^(ν k) (ℂ × ℂ)
    letI rg : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    letI lg : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    let V₀ := Fin lowestNegativeType.dim → ℂ
    let d₀ := quaternionicCompactMatrixLieHom s lowestNegativeType.action
    let inc₀ := (exchangePlaneLeviLieHom f).comp
      (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement f) ℂ))
    let d := d₀.comp inc₀
    letI rv : LieRingModule exchangeLie V₀ := LieRingModule.compLieHom V₀ d
    letI lv : LieModule ℂ exchangeLie V₀ := LieModule.compLieHom V₀ d
    ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    [LieModule.IsIrreducible ℂ exchangeLie U]
    (v : U) (hv : v ≠ 0)
    (hH : ∀ x y : ℂ, ⁅exchangeH x y, v⁆ =
      ((max (ν 0) (ν 1) : ℕ) * (x : ℂ) + (min (ν 0) (ν 1) : ℕ) * (y : ℂ)) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0),
    letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
    ∀ Φ : U →ₗ⁅ℂ,G⁆ W₂, Φ ≠ 0 →
      ∃ K : U →ₗ⁅ℂ,exchangeLie⁆ V₀,
        (∀ u, IsTop (F₀ (K u))) ∧ (∀ u, Φ u = project (F₀ (K u))) := by
  classical
  intro s exchangeFibreCartan project IsTop G ν W₂ V₀ d₀ inc₀ d
  letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  letI : LieRingModule exchangeLie V₀ := LieRingModule.compLieHom V₀ d
  letI : LieModule ℂ exchangeLie V₀ := LieModule.compLieHom V₀ d
  intro U _ _ _ _ _ _ v hv hH hE₀ hE₁
  letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
  intro Φ hΦ
  letI : Nontrivial U := nontrivial_of_ne v 0 hv
  obtain ⟨v₀, w, hv₀, hH₀, hP₀, hP₁, hSpan, hWeight, c, hc, hF₀⟩ :=
    hFrame
  obtain ⟨K, hK, hvK⟩ := exists_injective_lieHom_of_same_exchange_highest
    (max (ν 0) (ν 1) : ℕ) (min (ν 0) (ν 1) : ℕ) v v₀ hv hv₀
      hH hH₀ hE₀ hE₁ hP₀ hP₁
  have hwRange : w ∈ K.range.toSubmodule := by
    apply hSpan _ _ (show v₀ ∈ K.range from ⟨v, hvK⟩)
    intro X z hz
    exact K.range.lie_mem hz
  obtain ⟨u₀, hu₀⟩ : ∃ u : U, K u = w := hwRange
  let D := d₀ (exchangePlaneComplementTotal f)
  let q : ℂ := ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ)
  have hDsum : D = ∑ k : ExchangePlaneComplement f,
      d₀ (minusculeDiagonal (Pi.single k.val (1 : ℂ))).val := by
    exact (congrArg d₀ hsum).trans (map_sum d₀ _ _)
  have hDw : D w = q • w := by
    rw [hDsum, LinearMap.sum_apply]
    change (∑ k : ExchangePlaneComplement f, quaternionicCompactMatrixAction s lowestNegativeType.action
      (minusculeDiagonal (Pi.single k.val (1 : ℂ))).val w) = _
    simp only [q, Nat.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ hWeight k.val
  have hDCF (z : V₀) : F₀ (D z) = exchangeFibreCartan f (F₀ z) := by
    rw [hDsum, LinearMap.sum_apply, map_sum]
    unfold exchangeFibreCartan
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have h := hLineF k.val (TauCeti.slFinTwoBasis ℂ 2) z
    exact (congrArg (fun X ↦ F₀ (d₀ X z)) (minusculeLineLieHom_basis k.val 2).symm).trans h
  have hComm (X : exchangeLie) (z : V₀) : D (d X z) = d X (D z) := by
    have h₁ := exchangePlane_complement_commutes f f
      (exchangePlaneLocalLieEquiv f f X)
    have h₂ : ⁅exchangePlaneComplementTotal f, inc₀ X⁆ = 0 := congrArg Prod.snd h₁
    have h₃ : ⁅D, d X⁆ = 0 :=
      (d₀.map_lie _ _).symm.trans ((congrArg d₀ h₂).trans d₀.map_zero)
    exact sub_eq_zero.mp (LinearMap.congr_fun h₃ z)
  let E : LieSubmodule ℂ exchangeLie U :=
    { (D.comp K.toLinearMap - q • K.toLinearMap).ker with
      lie_mem := by
        intro X u hu
        change D (K u) - q • K u = 0 at hu
        change D (K ⁅X, u⁆) - q • K ⁅X, u⁆ = 0
        rw [K.map_lie]
        change D (d X (K u)) - q • d X (K u) = 0
        rw [hComm, sub_eq_zero.mp hu, map_smul, sub_self] }
  have huE : u₀ ∈ E := by
    change D (K u₀) - q • K u₀ = 0
    rw [hu₀, hDw, sub_self]
  have hProjectW : project (F₀ w) = c • quaternionicResidualCoefficientHighest ν := by
    change exchangeCoefficientPairProjection lam f
      (F₀ w) = _
    rw [hF₀, map_smul, exchangeCoefficientPairProjection_highest]
  have hProjectW₀ : project (F₀ w) ≠ 0 := by
    rw [hProjectW]
    exact smul_ne_zero hc (quaternionicResidualCoefficientHighest_ne_zero ν)
  have hE : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left (fun hbot ↦ by
    have hu : u₀ = 0 := by simpa only [hbot, LieSubmodule.mem_bot] using huE
    exact hProjectW₀ (by rw [← hu₀, hu, map_zero, map_zero, map_zero]))
  have hTop (u : U) : IsTop (F₀ (K u)) := by
    have hu : u ∈ E := by rw [hE]; exact LieSubmodule.mem_top u
    change D (K u) - q • K u = 0 at hu
    change exchangeFibreCartan f (F₀ (K u)) = q • F₀ (K u)
    rw [← hDCF, sub_eq_zero.mp hu, map_smul]
  let J := (project.comp F₀).comp K.toLinearMap
  let Ψ : U →ₗ⁅ℂ,G⁆ W₂ :=
    { J with
      map_lie' := by
        intro Y u
        change J ⁅Y, u⁆ = ⁅Y, J u⁆
        induction Y using DirectSum.induction_on with
        | zero => simp only [zero_lie, map_zero]
        | add X Y hX hY => simp only [add_lie, map_add, hX, hY]
        | of k X =>
          change project (F₀ (K ⁅minusculeIndependentLinesLieHom (DirectSum.of _ k X), u⁆)) =
            quaternionicSymmetricTensorLieAction ν (DirectSum.of _ k X) (J u)
          rw [minusculeIndependentLinesLieHom_of, K.map_lie, quaternionicSymmetricTensorLieAction_of]
          change project (F₀ (d₀ (exchangePlaneLeviLieHom f (minusculeLineLieHom k X, 0)) (K u))) =
            quaternionicSymmetricTensorFactorLieAction ν k X (J u)
          rw [exchangePlaneLeviLieHom_line]
          exact (congrArg project (hLineF (f k) X
            (K u))).trans (exchangeCoefficientPairProjection_factor_action lam f k X (F₀ (K u))) }
  have hΨ : Ψ ≠ 0 := by
    intro hz
    apply hProjectW₀
    have hh := DFunLike.congr_fun hz u₀
    change project (F₀ (K u₀)) = 0 at hh
    exact (congrArg (fun y ↦ project (F₀ y)) hu₀.symm).trans hh
  let bottom : Weight 2 := ![max (ν 0) (ν 1), min (ν 0) (ν 1)]
  obtain ⟨v₁, hLine⟩ := exchangeJointLowestLine ν bottom rfl rfl v hv hH hE₀ hE₁
  obtain ⟨c₁, _, hΦΨ⟩ := exchangeFrobeniusScalar ν v₁ (fun u hu ↦ by
    have h₀ := hu 0
    have h₁ := hu 1
    change ⁅minusculeIndependentLinesLieHom (finiteSl2Generator 0 2), u⁆ = _ at h₀
    change ⁅minusculeIndependentLinesLieHom (finiteSl2Generator 1 2), u⁆ = _ at h₁
    rw [exchangeIndependentLines_generator] at h₀ h₁
    exact hLine u h₀ h₁) Φ Ψ hΦ hΨ
  refine ⟨c₁ • K, ?_, ?_⟩
  · intro u
    change IsTop (F₀ (c₁ • K u))
    have h := hTop u
    dsimp only [IsTop] at h ⊢
    rw [map_smul, map_smul, h, smul_comm]
  · intro u
    rw [hΦΨ]
    change c₁ • project (F₀ (K u)) = project (F₀ (c₁ • K u))
    rw [map_smul, map_smul]

end ClassicalFPP.SectionFive
