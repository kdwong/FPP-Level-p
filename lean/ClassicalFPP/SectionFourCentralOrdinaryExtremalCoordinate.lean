import ClassicalFPP.SectionFourCentralOrdinaryInducingPoints

/-! The positive extremal coefficient determines a bounded compact map. -/

noncomputable section

open Module ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

private theorem coord_diagonal {ι : Type} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (T : V →ₗ[ℂ] V) (c : ι → ℂ) (h : ∀ t, T (b t) = c t • b t)
    (u : ι) : (b.coord u).comp T = c u • b.coord u := by
  classical
  apply b.ext
  intro t
  rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply]
  by_cases ht : t = u
  · rw [ht]
  simp [Basis.coord_apply,ht]

private theorem two_zpow_eq {a b : ℤ} {c : ℂ} (hc : c ≠ 0)
    (h : (2 : ℂ) ^ a • c = (2 : ℂ) ^ b • c) : a = b := by
  have hp := mul_right_cancel₀ hc (show (2 : ℂ) ^ a * c = (2 : ℂ) ^ b * c from h)
  have hp' : (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
    simpa only [norm_zpow, Complex.norm_ofNat] using congrArg norm hp
  exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hp'

variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt

/-- The independent diagonal actions with eigenvalues two and one half. -/
def centralOrdinarySinglePlaneDiagonal (i k : Fin s) : ℂˣ :=
  if i = k then Units.mk0 2 (by norm_num : (2 : ℂ) ≠ 0) else 1

/-- If the degrees of a compact representation along each plane lie between
minus two and two, an intertwiner into the prescribed inducing representation
is determined by its coefficient at the tensor of positive lowest vectors. -/
theorem centralOrdinaryInducing_zero_of_positiveCoordinate_zero
    {l W Q : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ O W) (B : Basis Q ℂ W)
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (hd : ∀ (k : Fin s) (x : O →ₐ[ℂ] ℂ),
      (∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k)) →
      (∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = 1) →
      ∀ b : Q, ∃ v : ℤ, |v| ≤ 2 ∧ atPoint x d (B b) = (2 : ℂ) ^ v • B b)
    (F : W →ₗ[ℂ] Z.V) (hF : F.rTensor O ∘ₗ d.coact = Z.coact ∘ₗ F)
    (hzero : (R.basis.coord (fun _ ↦ (true, 0))).comp F = 0) : F = 0 := by
  classical
  let a₀ : Fin s → Bool × ℕ := fun _ ↦ (true, 0)
  have hdiag (k : Fin s) :
      ∃ x : O →ₐ[ℂ] ℂ,
        (∀ b : Q, ∃ v : ℤ, |v| ≤ 2 ∧ atPoint x d (B b) = (2 : ℂ) ^ v • B b) ∧
        ∀ u : Fin s → Bool × ℕ,
          atPoint x Z.coaction (R.basis u) =
            (2 : ℂ) ^ (if (u k).1 then (2 + 2 * (u k).2 : ℤ) else -(2 + 2 * (u k).2 : ℤ)) •
              R.basis u := by
    let z (i : Fin s) := centralOrdinarySinglePlaneDiagonal i k
    obtain ⟨x, hγ, hℓ, hx⟩ :=
      centralOrdinaryInducing_exists_monomialPoint hs S R z (fun _ ↦ false) (fun _ ↦ 1)
        (fun _ ↦ one_pow 2)
    refine ⟨x, hd k x hγ hℓ, ?_⟩
    intro u
    rw [hx]
    simp only [Bool.false_eq_true, if_false, Finset.prod_const_one, one_mul, Prod.mk.eta]
    have hi (i : Fin s) (hi : i ≠ k) :
        (if (u i).1 then ((z i : ℂˣ) : ℂ) else ↑((z i)⁻¹)) ^ (2 + 2 * (u i).2) = 1 := by
      have hz : z i = 1 := if_neg hi
      cases (u i).1 <;> simp [hz]
    rw [Finset.prod_eq_single k (fun i _ hi' ↦ hi i hi') (by simp)]
    have hz : z k = Units.mk0 2 (by norm_num : (2 : ℂ) ≠ 0) := if_pos rfl
    cases (u k).1 <;> simp [hz, ← zpow_natCast]
  have hrefl (u : Fin s → Bool × ℕ) (hu : ∀ i, (u i).2 = 0) :
      ∃ x : O →ₐ[ℂ] ℂ,
        (R.basis.coord a₀).comp (atPoint x Z.coaction) = R.basis.coord u := by
    let flip (i : Fin s) : Bool := !(u i).1
    let σ (t : Fin s → Bool × ℕ) (i : Fin s) :=
      (if flip i then !(t i).1 else (t i).1, (t i).2)
    obtain ⟨x, _, _, hx⟩ :=
      centralOrdinaryInducing_exists_monomialPoint hs S R (fun _ ↦ 1) flip (fun _ ↦ 1)
        (fun _ ↦ one_pow 2)
    refine ⟨x, R.basis.ext fun t ↦ ?_⟩
    have hx' : atPoint x Z.coaction (R.basis t) = R.basis (σ t) := by
      rw [hx]
      simp only [Units.val_one, inv_one, ite_self, one_pow, Finset.prod_const_one,
        mul_one, one_smul, σ]
    have he : σ t = a₀ ↔ t = u := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        have h1 := congrArg Prod.fst hi
        have h2 := congrArg Prod.snd hi
        apply Prod.ext
        · cases htu : (t i).1 <;> cases huu : (u i).1 <;> simp_all [σ, flip, a₀]
        · exact h2.trans (hu i).symm
      · rintro rfl
        funext i
        apply Prod.ext
        · cases h : (t i).1 <;> simp [σ, flip, a₀, h]
        · exact hu i
    change R.basis.coord a₀ (atPoint x Z.coaction (R.basis t)) = R.basis.coord u (R.basis t)
    rw [hx']
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, he]
  apply B.ext
  intro b
  apply R.basis.repr.injective
  ext u
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  change R.basis.coord u (F (B b)) = 0
  by_cases hu : ∀ i, (u i).2 = 0
  · obtain ⟨x, hx⟩ := hrefl u hu
    have he := LinearMap.congr_fun hx (F (B b))
    rw [LinearMap.comp_apply, atPoint_natural x F hF] at he
    rw [← he]
    exact LinearMap.congr_fun hzero (atPoint x d (B b))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    obtain ⟨x, hbounded, hZ⟩ := hdiag k
    obtain ⟨v, hv, hb⟩ := hbounded b
    let w (t : Fin s → Bool × ℕ) : ℤ :=
      if (t k).1 then (2 + 2 * (t k).2 : ℤ) else -(2 + 2 * (t k).2 : ℤ)
    have hc : (R.basis.coord u).comp (atPoint x Z.coaction) =
        (2 : ℂ) ^ w u • R.basis.coord u :=
      coord_diagonal R.basis _ (fun t ↦ (2 : ℂ) ^ w t) hZ u
    have he : atPoint x Z.coaction (F (B b)) = (2 : ℂ) ^ v • F (B b) :=
      (atPoint_natural x F hF (B b)).trans
        ((congrArg F hb).trans (F.map_smul _ (B b)))
    by_contra hne
    have hw : v = w u := by
      apply two_zpow_eq hne
      exact ((R.basis.coord u).map_smul _ (F (B b))).symm.trans
        ((congrArg (R.basis.coord u) he.symm).trans (LinearMap.congr_fun hc (F (B b))))
    have hv' := abs_le.mp hv
    cases h : (u k).1 <;> simp only [w, h, Bool.false_eq_true, if_false, if_true] at hw <;> omega

end ClassicalFPP.SectionFour
