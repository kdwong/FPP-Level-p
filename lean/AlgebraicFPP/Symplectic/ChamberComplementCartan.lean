import ClassicalFPP.SectionFiveExchangePlaneDegree
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct
import ClassicalFPP.SymplecticLineInclusion
import ClassicalFPP.RationalTangent

/-! The complement of an exchange plane and the residual quaternionic lines. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}

theorem hOrdinaryPositiveResidualLine (j : Fin m)
    (g : Matrix.symplecticGroup (Fin 1) ℂ) :
    quaternionicOrdinaryCompactPositiveHom s m ℂ
        (1, symplecticLineInclusion (Fin m) ℂ j g) =
      symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g := by
  have hcross (a : Fin s) (b : Fin m) : a.castAdd m ≠ b.natAdd s := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hcross' (a : Fin s) (b : Fin m) : b.natAdd s ≠ a.castAdd m := (hcross a b).symm
  apply Subtype.ext
  ext (u | u) (v | v)
  all_goals
    refine Fin.addCases (fun u ↦ ?_) (fun u ↦ ?_) u
  all_goals
    refine Fin.addCases (fun v ↦ ?_) (fun v ↦ ?_) v
  all_goals
    simp [quaternionicOrdinaryCompactPositiveHom, symplecticReindex,
      symplecticCoordinateReindex, symplecticDirectSum,
      quaternionicCompactBlockCoordinatesRing, symplecticLineInclusion,
      symplecticLineProduct, symplecticLineProductMatrix,
      Matrix.reindexAlgEquiv, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      symplecticLineIndices, Matrix.blockDiagonal_apply, Pi.mulSingle_apply,
      Matrix.fromBlocks, Matrix.one_apply, hcross, hcross']

theorem hTrivialRationalPoint {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (p : B →ₐ[ℂ] ℂ) (v : V) :
    atPoint p (TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := V)) v = v := by
  change LinearMap.tensorComponent p.toLinearMap (v ⊗ₜ[ℂ] (1 : B)) = v
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]

theorem hTrivialRationalDifferential {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
    letI : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
    lieAction V D v = 0 := by
  change LinearMap.tensorComponent (tangentFunctional B D) (v ⊗ₜ[ℂ] (1 : B)) = 0
  have hz : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    simp only [D.val.map_one_eq_zero, map_zero]
  rw [LinearMap.tensorComponent_tmul, hz, zero_smul]

theorem hExchangeComplementCartanSum (e : Fin 2 ↪ Fin s) :
    (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)), exchangePlaneComplementTotal e) =
      (∑ j : ExchangePlaneComplement e,
        ((minusculeDiagonal (Pi.single (j.val.castAdd m) (1 : ℂ))).val,
          (minusculeDiagonal (Pi.single j.val (1 : ℂ))).val)) +
      ∑ j : Fin m, ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) := by
  let diagonal (r : ℕ) : (Fin r → ℂ) →ₗ[ℂ] LieAlgebra.Symplectic.sp (Fin r) ℂ :=
    (SectionFour.symplecticLevi (I := Fin r)).toLinearMap.comp (Matrix.diagonalLinearMap (Fin r) ℂ ℂ)
  have hComp {r : ℕ} (g : Fin 2 ↪ Fin r) :
      exchangePlaneComplementTotal g = diagonal r (fun j ↦ if j ∈ Set.range g then 0 else 1) := by
    have hz : (minusculeDiagonal (fun _ : Fin 2 ↦ (0 : ℂ))).val = 0 := by
      apply Subtype.ext
      simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix]
    change exchangePlaneLeviLieHom g
      (0, (minusculeDiagonal (fun _ : ExchangePlaneComplement g ↦ (1 : ℂ))).val) = _
    rw [← hz, exchangePlaneLeviLieHom_diagonal]
    change (minusculeDiagonal _).val = (minusculeDiagonal _).val
    congr 1
    apply congrArg minusculeDiagonal
    funext j
    obtain ⟨j, rfl⟩ := (exchangePlaneIndexEquiv g).surjective j
    rw [Equiv.symm_apply_apply]
    rcases j with (j | j)
    · simp [exchangePlaneIndexEquiv_left]
    · simp [exchangePlaneIndexEquiv_right, j.property]
  let χ : Fin s → ℂ := fun j ↦ if j ∈ Set.range e then 0 else 1
  let positiveCharacter : Fin (s + m) → ℂ :=
    fun j ↦ Sum.elim χ (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)
  let p :
    (Fin (s + m) → ℂ) →ₗ[ℂ] (Fin s → ℂ) := LinearMap.pi fun j : Fin s ↦ LinearMap.proj (j.castAdd m)
  let D := (diagonal (s + m)).prod ((diagonal s).comp p)
  have hD : D positiveCharacter =
      (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)), exchangePlaneComplementTotal e) := by
    rw [hComp, hComp]
    apply Prod.ext
    · change diagonal (s + m) positiveCharacter = diagonal (s + m) _
      congr 1
      funext j
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · have h : j.castAdd m ∈ Set.range (e.trans (Fin.castAddEmb m)) ↔ j ∈ Set.range e := by
          simp only [Set.mem_range, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.castAdd_inj]
        simp only [positiveCharacter, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, χ, h]
      · have h : j.natAdd s ∉ Set.range (e.trans (Fin.castAddEmb m)) := by
          rintro ⟨k, hk⟩
          have hh := congrArg Fin.val hk
          simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.val_castAdd, Fin.val_natAdd] at hh
          omega
        simp only [positiveCharacter, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, if_neg h]
    · change diagonal s (p positiveCharacter) = diagonal s χ
      congr 1
      funext j
      simp [p, positiveCharacter]
  have hPaired (j : Fin s) :
      D (Pi.single (j.castAdd m) (1 : ℂ)) =
        ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
          (minusculeDiagonal (Pi.single j (1 : ℂ))).val) := by
    have hp : p (Pi.single (j.castAdd m) (1 : ℂ)) = Pi.single j 1 := by
      ext k
      simp [p, Pi.single_apply]
    change (diagonal (s + m) _, diagonal s (p _)) = _
    rw [hp]
    rfl
  have hResidual (j : Fin m) :
      D (Pi.single (j.natAdd s) (1 : ℂ)) =
        ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) := by
    have hp : p (Pi.single (j.natAdd s) (1 : ℂ)) = 0 := by
      ext k
      have h : k.castAdd m ≠ j.natAdd s := by
        intro h
        have hh := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
        omega
      simp [p, Pi.single_apply, h, Ne.symm h]
    change (diagonal (s + m) _, diagonal s (p _)) = _
    rw [hp, map_zero]
    rfl
  have hrow : (∑ j : Fin (s + m), positiveCharacter j • Pi.single j (1 : ℂ)) = positiveCharacter := by
    ext j
    simp [Pi.single_apply]
  rw [← hD, ← hrow, map_sum, Fin.sum_univ_add]
  simp only [map_smul, hPaired, hResidual, positiveCharacter, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, one_smul]
  congr 1
  rw [← (exchangePlaneIndexEquiv e).sum_comp (fun j ↦ χ j •
    ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
      (minusculeDiagonal (Pi.single j (1 : ℂ))).val)), Fintype.sum_sum_type]
  have hfront (j : Fin 2) : χ (e j) = 0 := if_pos ⟨j, rfl⟩
  have hback (j : ExchangePlaneComplement e) : χ j.val = 1 := if_neg j.property
  simp only [exchangePlaneIndexEquiv_left, exchangePlaneIndexEquiv_right,
    hfront, hback, zero_smul, one_smul, Finset.sum_const_zero, zero_add]

end ClassicalFPP.SectionFive.Chamber
