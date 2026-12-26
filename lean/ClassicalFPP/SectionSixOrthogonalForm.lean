import ClassicalFPP.SectionSixOrientedBasis
import ClassicalFPP.SectionSixRationalAction
import ClassicalFPP.SectionSixAxisForms

/-! Skew symmetry and the two opposed weights of an orthogonal row. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

variable {s δ : ℕ} {neg : Bool} {ρ : Representation ℂ K V}
  {D : CompactWeightData P} {e : Fin s → Dual ℂ D.h} {X : RationalAction κ ρ}

/-- A symmetric bilinear form preserved by the compact real group. -/
structure OrthogonalForm (ρ : Representation ℂ K V) where
  Q : LinearMap.BilinForm ℂ V
  symm : Q.IsSymm
  separating : ∀ x, Q x = 0 → x = 0
  invariant : ∀ k x y, Q (ρ k x) (ρ k y) = Q x y

theorem OrthogonalForm.skew (B : OrthogonalForm ρ) (X : RationalAction κ ρ)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv) (k : K) (Y : P.k) (x y : V) :
    B.Q (X.conjugate P k Y x) y + B.Q x (X.conjugate P k Y y) = 0 := by
  have h := ((X.differential k Y x).tensor (X.differential k Y y)).map
    (TensorProduct.lift B.Q)
  simp only [map_add, TensorProduct.lift.tmul, MonoidHom.comp_apply, B.invariant, map_one,
    Module.End.one_apply] at h
  exact h.unique (HasRegularDifferential.constant _ _ (B.Q x y)) hs

private theorem oriented_separated {z : Fin s → ℂ}
    (hp : ∀ i, 0 < (z i).re) (ha : StrictAnti fun i ↦ (z i).re)
    (i : Fin s) (j : VectorIndex s δ) (hj : j ≠ .inr (.inl i)) :
    orientedValue z δ neg (.inl i) + orientedValue z δ neg j ≠ 0 := by
  intro h
  have hz := congrArg Complex.re h
  have hi := hp i
  rcases j with k | k | k
  · have hk := hp k
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · have he : (z k).re < (z i).re := ha hlt
      simp [orientedValue, endSign] at hz
      split_ifs at hz <;> (try simp at hz) <;> linarith
    · simp [orientedValue, endSign] at hz
      split_ifs at hz <;> (try simp at hz) <;> linarith
    have he : (z i).re < (z k).re := ha hgt
    simp [orientedValue, endSign] at hz
    split_ifs at hz <;> (try simp at hz) <;> linarith
  · have hk := hp k
    have hn : i ≠ k := by rintro rfl; exact hj rfl
    have hne : (z i).re ≠ (z k).re := ha.injective.ne hn
    apply hne
    simp [orientedValue, endSign] at hz
    split_ifs at hz <;> (try simp at hz) <;> linarith
  · simp [orientedValue, endSign] at hz
    split_ifs at hz <;> (try simp at hz) <;> linarith

/-- In a diagonal basis the polar form has a single possible nonzero
entry on the row of a positive isotropic vector. Hence the opposite
coefficient of its infinitesimal image vanishes. -/
def OrthogonalForm.weightBasis (B : OrthogonalForm ρ) (X : RationalAction κ ρ)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv) (k : K)
    (ord : RowOrder D.positiveElement e) (neg : Bool)
    (b : Basis (VectorIndex s δ) ℂ V)
    (hd : ∀ (T : D.h) j, X.conjugate P k T.val (b j) =
      orientedValue (fun i ↦ e i T) δ neg j • b j) :
    OrthogonalWeightBasis (X.conjugate P k) e δ neg where
  b := b
  diagonal := hd
  paired := by
    intro Y i
    let v := b (.inl i)
    let j : VectorIndex s δ := .inr (.inl i)
    have he : B.Q v = B.Q v (b j) • b.coord j := by
      apply b.ext
      intro t
      by_cases ht : t = j
      · subst t
        simp [Basis.coord_apply]
      have h := B.skew X hs k D.positiveElement.val (b (.inl i)) (b t)
      rw [hd, hd, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at h
      have hz := (mul_eq_zero.mp h).resolve_left
        (oriented_separated (neg := neg) (z := fun i ↦ e i D.positiveElement) ord.pos ord.anti i t ht)
      simp [Basis.coord_apply, ht, v, hz]
    have hn : B.Q v (b j) ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at he
      exact b.ne_zero (.inl i) (B.separating v he)
    have h := B.skew X hs k Y v v
    rw [B.symm.eq] at h
    have hz : B.Q v (X.conjugate P k Y v) = 0 := by
      rw [← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [he, LinearMap.smul_apply, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn

def IntegralDatum.smallOrthogonal {R : IntegralDatum} {β : Representation ℂ K R.SmallSpace}
    (inv : ∀ k x y, R.smallForm (β k x) (β k y) = R.smallForm x y) : OrthogonalForm β where
  Q := R.smallForm
  symm := R.smallForm_symm
  invariant := inv
  separating := by
    intro x h
    funext i
    have hz := LinearMap.congr_fun h (Pi.basisFun ℂ _ (R.dualAxis i))
    rw [R.smallForm_symm.eq, R.smallForm_basis, R.dualAxis_involutive i] at hz
    simpa [Basis.coord_apply] using hz

end ClassicalFPP.SectionSix
