import ClassicalFPP.SectionEightIntertwiningActions

/-! A product of normalized elementary intertwiners acting on the area
forms. Only strict inequalities require intertwining operators. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {τ : Representation ℂ K W}
  {n : ℕ} {c : ℝ} {ξ : Fin (n+1) → ℝ}
  (M : (Fin (n+1) → ℝ) → HC.{u} P) (s : ∀ x, (M x).obj.V)
  (U : ∀ x, Fin (n+1) → τ.IntertwiningMap (M x).obj.compactAction)

local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

/-- Existence of a normalized map on the prescribed subspace of area forms. -/
def fixedOnAreas (x y : I → ℝ) (S : (I → ℝ) → Prop) : Prop :=
  ∃ p : M x ⟶ M y, GK.linear p.hom (s x) = s y ∧
    ∀ f, S f → ∀ v, GK.linear p.hom (areaMap (U x) f v) = areaMap (U y) f v

theorem fixedOnAreas_of_eq {x y : I → ℝ} (he : x = y) (S : (I → ℝ) → Prop) :
    fixedOnAreas M s U x y S := by
  subst y
  exact ⟨𝟙 _,rfl,fun _ _ _ ↦ rfl⟩

/-- The long product acts by the signed plane operators. Equal exponents
and a zero end exponent use the identity morphism, including when the
last transition coefficient vanishes. -/
theorem normalized_product (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    (X : W → g)
    (ha : ∀ w : Signed n, ∀ v, (M (act w ξ)).obj.lieAction (X v) (s (act w ξ)) =
      areaMap (U (act w ξ)) (planeCoefficients c (act w ξ)) v)
    (hs : ∀ (w : Signed n) (i : Fin n), act w ξ i.castSucc < act w ξ i.succ →
      fixedOnAreas M s U (act (swap w i) ξ) (act w ξ) (fun f ↦ f i.castSucc = f i.succ))
    (he : ∀ w : Signed n, act w ξ l < 0 →
      fixedOnAreas M s U (act (flip w) ξ) (act w ξ) (fun f ↦ f l = 0))
    (w : Signed n) :
    ∃ p : M ξ ⟶ M (act w ξ), GK.linear p.hom (s ξ) = s (act w ξ) ∧
      AreaFactorization ξ c 1 (U ξ) w _ p (U (act w ξ)) := by
  refine Signed.induction label label_strict.antitone (fun j ↦ (label_pos j).le)
    (fun a ↦ ∃ p : M ξ ⟶ M (act a ξ), GK.linear p.hom (s ξ) = s (act a ξ) ∧
      AreaFactorization ξ c 1 (U ξ) a _ p (U (act a ξ))) ?_ ?_ ?_ w
  · intro w hw
    rw [label_faithful w hw]
    exact ⟨𝟙 _,rfl,.one⟩
  · rintro w i hi ⟨q,hq,hprev⟩
    have hs' : fixedOnAreas M s U (act (swap w i) ξ) (act w ξ)
        (fun f ↦ f i.castSucc = f i.succ) := by
      rcases (act_mono hξ hn w _ _ hi.le).eq_or_lt with h|h
      · apply fixedOnAreas_of_eq
        rw [swap_act]
        ext j
        by_cases hj : j = i.castSucc
        · subst j; simp [adjacent,h]
        by_cases hj' : j = i.succ
        · subst j; simp [adjacent,h]
        exact congrArg (act w ξ) (Equiv.swap_apply_of_ne_of_ne hj hj')
      exact hs w i h
    obtain ⟨p,hp,hfix⟩ := hs'
    refine ⟨q ≫ p,?_,.pair i hi hprev p hfix ?_⟩
    · change GK.linear p.hom (GK.linear q.hom (s ξ)) = _
      rw [hq,hp]
    exact exchange_identity (x := act w ξ) i p hp hfix (ha (swap w i)) (ha w)
  rintro w hl ⟨q,hq,hprev⟩
  have he' : fixedOnAreas M s U (act (flip w) ξ) (act w ξ)
      (fun f ↦ act w ξ l = 0 ∨ f l = 0) := by
    rcases (act_last_nonpos hn w hl).eq_or_lt with h|h
    · apply fixedOnAreas_of_eq
      rw [flip_act]
      funext j
      by_cases hj : j = l <;> simp [lastChange,hj,h]
    obtain ⟨p,hp,hfix⟩ := he w h
    exact ⟨p,hp,fun f hf ↦ hfix f (hf.resolve_left h.ne)⟩
  obtain ⟨p,hp,hfix⟩ := he'
  have hs' := fun (f : I → ℝ) (hf : f l = 0) ↦ hfix f (Or.inr hf)
  refine ⟨q ≫ p,?_,.last hl hprev p hs' ?_ ?_⟩
  · change GK.linear p.hom (GK.linear q.hom (s ξ)) = _
    rw [hq,hp]
  · refine end_identity (x := act w ξ) (X := X) p hp hs' ?_ (ha w)
    simpa only [flip_act] using ha (flip w)
  intro _ h v
  rw [one_smul]
  exact hfix _ (Or.inl (neg_eq_zero.mp h)) v

end ClassicalFPP.SectionEight
