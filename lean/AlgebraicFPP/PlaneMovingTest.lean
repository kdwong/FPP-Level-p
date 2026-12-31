import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMovingWalls
import AlgebraicFPP.PlaneExchangeKernel

/-! Reduction of moving walls to a plane exchange or an end with positive exponent. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option pp.universes false
namespace ClassicalFPP.SectionSeven.SignedOrder

variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ} {j : Fin r}
  {a b d : Grade r}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)


local notation "ax" => (Sum.elim id id : Idx → Fin r)
local notation "I₀" => moving l x h
local notation "par" => line x (I₀)

theorem moving_dichotomy (P : Planes m l x h) (t : Ray) {p q : Idx}
    (hs : w (slope I₀) p ≠ w (slope I₀) q)
    (hy : w (par t) p ≤ w (par t) q) :
    (∃ i k, i ≠ k ∧ l k ≤ l i ∧ (ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) ∧
      PlaneExchange.Crossing l x h t.val i k (w (par t) q - w (par t) p)) ∨
    (∃ i ∈ I₀, p = Sum.inr i ∧ q = Sum.inl i ∧ w (par t) q = x i + t.val) := by
  rcases lt_or_gt_of_ne hs with hs|hs
  · by_cases he : ax p = ax q
    · right
      rcases p with i|i <;> rcases q with k|k <;>
        simp only [weight_pos,weight_neg,Sum.elim,id] at he hs ⊢ <;> subst k
      · exact (lt_irrefl _ hs).elim
      · by_cases hi : i ∈ I₀ <;> norm_num [slope,hi] at hs
      · have hi : i ∈ I₀ := by
          by_contra hn
          norm_num [slope,hn] at hs
        exact ⟨i,hi,rfl,rfl,by simp [line,move,hi]⟩
      · exact (lt_irrefl _ hs).elim
    left
    have e := exchange_parameter (x := x) (l := l) (h := h) (p := p) (q := q) hs t.val
    rcases le_total (l (ax q)) (l (ax p)) with h₁|h₁
    · exact ⟨_,_,he,h₁,Or.inl ⟨rfl,rfl⟩,Or.inl e⟩
    exact ⟨_,_,Ne.symm he,h₁,Or.inr ⟨rfl,rfl⟩,Or.inl e.symm⟩
  obtain ⟨i,k,hi,hk,_,hxi,hl,he,hx⟩ := sorting_pair P t.property (p := p) (q := q) hs hy
  exact Or.inl ⟨i,k,fun eq ↦ hi (eq.symm ▸ hk),hl.le,he,Or.inr ⟨hi,hk,hxi,hx⟩⟩

theorem moving_of_local (P : Planes m l x h) (T : Operators (line x (moving l x h)))
    (dim : ∀ a b, finrank ℂ (T.W a) = finrank ℂ (T.W b))
    (ex : ∀ t a b (f : Forward (par t) a b), Adjacent a b →
      ∀ p q, Crosses a b p q → ∀ i k, i ≠ k → l k ≤ l i →
      (ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) →
      PlaneExchange.Crossing l x h t.val i k (w (par t) q - w (par t) p) →
      Function.Injective (T.operator t a b f))
    (en : ∀ t a b (f : Forward (par t) a b), Adjacent a b →
      ∀ i ∈ I₀, Crosses a b (Sum.inr i) (Sum.inl i) →
      (l i : ℝ)/2 < x i + t.val → Function.Injective (T.operator t a b f)) :
    OnMovingWalls (I₀) T := by
  intro t a b f ha p q hp hs
  suffices h : Function.Injective (T.operator t a b f) from
    ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim a b)).mp h⟩
  rcases moving_dichotomy P t (p := p) (q := q) hs (f p q hp) with ⟨i,k,hd,hk,ho,hc⟩|⟨i,hi,rfl,rfl,_⟩
  · exact ex t a b f ha p q hp i k hd hk ho hc
  exact en t a b f ha i hi hp (P.end_strict hi t.property)

#print axioms moving_dichotomy
#print axioms moving_of_local
end ClassicalFPP.SectionSeven.SignedOrder
