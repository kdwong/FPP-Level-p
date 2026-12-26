import ClassicalFPP.SectionFiveExchangeSignedDegree

/-! The actual complementary Cartan equation follows from the full inducing weights. -/

noncomputable section
open LieAlgebra
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

private def diagonalLinear (r : ℕ) :
    (Fin r → ℂ) →ₗ[ℂ] LieAlgebra.Symplectic.sp (Fin r) ℂ :=
  (SectionFour.symplecticLevi (I := Fin r)).toLinearMap.comp
    (Matrix.diagonalLinearMap (Fin r) ℂ ℂ)

private theorem complement_diagonal {r : ℕ} (e : Fin 2 ↪ Fin r) :
    exchangePlaneComplementTotal e =
      diagonalLinear r (fun j ↦ if j ∈ Set.range e then 0 else 1) := by
  have hz : (minusculeDiagonal (fun _ : Fin 2 ↦ (0 : ℂ))).val = 0 := by
    apply Subtype.ext
    simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix]
  change exchangePlaneLeviLieHom e
      (0, (minusculeDiagonal (fun _ : ExchangePlaneComplement e ↦ (1 : ℂ))).val) = _
  rw [← hz, exchangePlaneLeviLieHom_diagonal]
  change (minusculeDiagonal _).val = (minusculeDiagonal _).val
  apply congrArg (fun a : Fin r → ℂ ↦ (minusculeDiagonal a).val)
  funext j
  obtain ⟨x, rfl⟩ := (exchangePlaneIndexEquiv e).surjective j
  cases x with
  | inl i =>
    rw [(exchangePlaneIndexEquiv e).symm_apply_apply, exchangePlaneIndexEquiv_left]
    simp
  | inr j =>
    rw [(exchangePlaneIndexEquiv e).symm_apply_apply, exchangePlaneIndexEquiv_right]
    simp [j.property]

/-- The complement of a chosen pair includes all residual positive
coordinates. Consequently the original complementary Cartan equation
follows from the ordinary weights and vanishing residual weights. -/
theorem exchangePlane_complement_weight_of_full_coordinate_weights
    (s m : ℕ) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ ×
      LieAlgebra.Symplectic.sp (Fin s) ℂ) →ₗ[ℂ] Module.End ℂ M)
    (e : Fin 2 ↪ Fin s) (lam : Fin s → ℂ) (w : M)
    (ho : ∀ i : Fin s, L ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
      (minusculeDiagonal (Pi.single i 1)).val) w = lam i • w)
    (hr : ∀ j : Fin m, L ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0) :
    L (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
      exchangePlaneComplementTotal e) w = (∑ j : ExchangePlaneComplement e, lam j.val) • w := by
  let c : Fin s → ℂ := fun i ↦ if i ∈ Set.range e then 0 else 1
  let b : Fin (s + m) → ℂ := fun j ↦
    Sum.elim c (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)
  let front : (Fin (s + m) → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
    LinearMap.pi (fun i ↦ LinearMap.proj (i.castAdd m))
  let D := (diagonalLinear (s + m)).prod ((diagonalLinear s).comp front)
  let T := (L.comp D).flip w
  have hb : D b = (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
      exchangePlaneComplementTotal e) := by
    rw [complement_diagonal, complement_diagonal]
    apply Prod.ext
    · change diagonalLinear (s + m) b = diagonalLinear (s + m) _
      congr 1
      funext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · have he : i.castAdd m ∈ Set.range (e.trans (Fin.castAddEmb m)) ↔ i ∈ Set.range e := by
          simp only [Set.mem_range, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.castAdd_inj]
        simp only [b, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, c, he]
      · have he : i.natAdd s ∉ Set.range (e.trans (Fin.castAddEmb m)) := by
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        simp only [b, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, if_neg he]
    · change diagonalLinear s (front b) = diagonalLinear s c
      congr 1
      funext i
      simp [front, b]
  have hfront (i : Fin s) :
      front (Pi.single (i.castAdd m) (1 : ℂ)) = Pi.single i 1 := by
    ext j
    simp [front, Pi.single_apply]
  have htail (j : Fin m) : front (Pi.single (j.natAdd s) (1 : ℂ)) = 0 := by
    ext i
    have hn : i.castAdd m ≠ j.natAdd s := by
      intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    simp [front, Pi.single_apply, hn, Ne.symm hn]
  have hTo (i : Fin s) : T (Pi.single (i.castAdd m) (1 : ℂ)) = lam i • w := by
    change L (diagonalLinear (s + m) (Pi.single (i.castAdd m) 1),
      diagonalLinear s (front (Pi.single (i.castAdd m) 1))) w = _
    rw [hfront]
    exact ho i
  have hTr (j : Fin m) : T (Pi.single (j.natAdd s) (1 : ℂ)) = 0 := by
    change L (diagonalLinear (s + m) (Pi.single (j.natAdd s) 1),
      diagonalLinear s (front (Pi.single (j.natAdd s) 1))) w = _
    rw [htail, (diagonalLinear s).map_zero]
    exact hr j
  have hrow : (∑ j : Fin (s + m), b j • Pi.single j (1 : ℂ)) = b := by
    ext i
    simp [Pi.single_apply]
  have he : T b = (∑ i : Fin s, c i * lam i) • w := by
    calc
      T b = T (∑ j : Fin (s + m), b j • Pi.single j (1 : ℂ)) := congrArg T hrow.symm
      _ = ∑ j : Fin (s + m), b j • T (Pi.single j 1) := by rw [map_sum]; simp only [map_smul]
      _ = (∑ i : Fin s, c i * lam i) • w := by
        rw [Fin.sum_univ_add]
        simp only [hTo, hTr, b, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr,
          smul_zero, Finset.sum_const_zero, add_zero, smul_smul]
        rw [Finset.sum_smul]
  have hsum : (∑ i : Fin s, c i * lam i) = ∑ j : ExchangePlaneComplement e, lam j.val := by
    have hc₀ (i : Fin 2) : c (e i) = 0 := if_pos ⟨i, rfl⟩
    have hc₁ (j : ExchangePlaneComplement e) : c j.val = 1 := if_neg j.property
    rw [← (exchangePlaneIndexEquiv e).sum_comp (fun i ↦ c i * lam i), Fintype.sum_sum_type]
    simp only [exchangePlaneIndexEquiv_left, exchangePlaneIndexEquiv_right,
      hc₀, hc₁, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
  change L _ w = _
  rw [← hb]
  exact he.trans (congrArg (fun z : ℂ ↦ z • w) hsum)

end ClassicalFPP.SectionFive
