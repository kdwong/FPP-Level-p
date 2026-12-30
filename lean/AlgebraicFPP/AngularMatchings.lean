import AlgebraicFPP.PairedExponents
import AlgebraicFPP.AngularLists

/-! The angular difference and the Hermitian dual determine all spherical lists.
On a residual real factor the two signs have the same slot. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP.SectionNine
variable {I J L : Type} [Fintype I] {a : I → L}
  {kind : L → FactorKind} {f : Bool → I → J}

/-- After labeling the diagonal entries by the angular degrees, a column
of each degree has the prescribed difference. The Hermitian duality of
columns preserves the degree. Scalar translations of all entries cancel. -/
def Matched (a : I → L) (kind : L → FactorKind) (f : Bool → I → J) (v : J → ℝ) : Prop :=
  (∀ i, v (f true i) - v (f false i) = 2 * (kind (a i)).shift) ∧
  ∃ r : Equiv.Perm I, (∀ i, a (r i) = a i) ∧
    ∀ i j, v (f true i) - v (f true j) = v (f false (r j)) - v (f false (r i))

theorem Matched.exponents {v : J → ℝ} (h : Matched a kind f v) :
    ∃ u, SymmetricExponents a u ∧ ∃ c : ℝ,
      ∀ (b : Bool) i, v (f b i) = u i / (kind (a i)).scale +
        (if b then (kind (a i)).shift else -(kind (a i)).shift) + c := by
  obtain ⟨hd,r,hr,hh⟩ := h
  obtain ⟨w,⟨p,hp,hw⟩,c,hpos,hneg⟩ :=
    paired_exponents (a := a) (x := v ∘ f true) (y := v ∘ f false)
      (fun k ↦ 2 * (kind k).shift) (Equiv.refl I) r (fun _ ↦ rfl) hr hd hh
  let u := fun i ↦ w i / 2 * (kind (a i)).scale
  refine ⟨u,⟨p,hp,?_⟩,c,?_⟩
  · intro i
    simp only [u,hp,hw,neg_div,neg_mul]
  intro b i
  have hs : (kind (a i)).scale ≠ 0 := by
    cases kind (a i) <;> norm_num [FactorKind.scale]
  unfold u
  rw [mul_div_cancel_right₀ _ hs]
  cases b
  · have he : v (f false i) = w i / 2 - 2 * (kind (a i)).shift / 2 + c := hneg i
    simp only [Bool.false_eq_true, if_false]
    linarith
  · have he : v (f true i) = w i / 2 + 2 * (kind (a i)).shift / 2 + c := hpos i
    simp only [if_true]
    linarith

theorem Matched.spectrum {v : J → ℝ} (h : Matched a kind f v)
    (Λ : (I → ℝ) → J → ℝ) {t : J → ℝ}
    (S : ∀ u, SymmetricExponents a u → AngularLists a u kind (Λ u) t)
    (hf : ∀ u hu, (S u hu).slot = f) :
    ∃ u, SymmetricExponents a u ∧ ∃ c : ℝ, ∀ j, v j = Λ u j + c := by
  obtain ⟨u,hu,c,hc⟩ := h.exponents
  refine ⟨u,hu,c,?_⟩
  intro j
  obtain ⟨b,i,rfl⟩ := (S u hu).cover j
  rw [(S u hu).spectrum,hf]
  exact hc b i

end ClassicalFPP.SectionNine
