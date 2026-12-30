import ClassicalFPP.SectionEightSignedGaps
import ClassicalFPP.SectionNineInertia

/-! Section 8. The area forms on the quaternionic planes and their duals. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n
open Signed RankOneTransition
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t c : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def pairParameter (x : I → ℝ) (S : Set I) (w : Signed n) (i : E) (s : ℝ) : ℝ :=
  act w x i.succ - act w x i.castSucc +
    (act w (speed S) i.succ - act w (speed S) i.castSucc) * s

def endParameter (x : I → ℝ) (S : Set I) (w : Signed n) (s : ℝ) : ℝ :=
  -act w x l + (-act w (speed S) l) * s

/-- The simple intertwining identities on the multiplicity space of the
exterior square or its dual. At the singular end only the action on the
fixed space is prescribed. -/
structure AreaOperators (x : I → ℝ) (S : Set I) (c : ℝ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  area : (I → ℝ) →ₗ[ℝ] V
  faithful : Function.Injective area
  R : E → Module.End ℝ V
  L : Module.End ℝ V
  involutive (i : E) : Function.Involutive (R i)
  last_involutive : Function.Involutive L
  permutes (i : E) (f : I → ℝ) : R i (area f) = area (f ∘ adjacent i)
  changes (f : I → ℝ) : L (area f) = area (lastChange f)
  T : ℝ → Module.End ℝ V
  fixed_end (u : ℝ) (v : V) : L v = v → T u v = v
  regular_end (u : ℝ) : c < u → T u = operator L c u
  A : Signed n → ℝ → Module.End ℝ V
  identity (s : ℝ) : 0 ≤ s → A (neutral n) s = LinearMap.id
  pair (w : Signed n) (i : E) (hi : act w label i.castSucc < act w label i.succ)
      (s : ℝ) (hs : 0 ≤ s) :
    A w s = (operator (R i) 2 (pairParameter x S w i s)).comp (A (swap w i) s)
  last (w : Signed n) (hi : act w label l < 0) (s : ℝ) (hs : 0 ≤ s) :
    A w s = (T (endParameter x S w s)).comp (A (flip w) s)

namespace AreaOperators
variable (F : AreaOperators x S c V)

/-- The factors internal to the velocity blocks are constant on the ray
and fix the sum of the moving area forms. They may have nonzero radical. -/
theorem internal (hz : Antitone (speed S)) (σ : Signed n) (hσ : act σ (speed S) = speed S) :
    (∀ s, 0 ≤ s → F.A σ s = F.A σ 0) ∧ F.A σ 0 (F.area (speed S)) = F.area (speed S) := by
  revert hσ
  apply Signed.induction label label_strict.antitone (fun i ↦ (label_pos i).le)
    (fun w ↦ act w (speed S) = speed S →
      (∀ s, 0 ≤ s → F.A w s = F.A w 0) ∧ F.A w 0 (F.area (speed S)) = F.area (speed S))
       _ _ _ σ
  · intro w hw _
    rw [label_faithful w hw]
    constructor
    · intro s hs
      rw [F.identity s hs,F.identity 0 le_rfl]
    rw [F.identity 0 le_rfl]
    rfl
  · intro w i hi ih hw
    have hle := act_mono hz (speed_nonneg S) w _ _ hi.le
    rw [hw] at hle
    have he := le_antisymm (hz Fin.castSucc_lt_succ.le) hle
    have ha := adjacent_fix i he
    obtain ⟨hc,hf⟩ := ih (by rw [swap_act,hw,ha])
    constructor
    · intro s hs
      rw [F.pair w i hi s hs,F.pair w i hi 0 le_rfl,hc s hs]
      simp only [pairParameter,hw,he,sub_self,zero_mul]
    rw [F.pair w i hi 0 le_rfl,LinearMap.comp_apply,hf]
    exact fixed (by rw [F.permutes,ha])
  intro w hi ih hw
  have hle := act_last_nonpos (speed_nonneg S) w hi
  rw [hw] at hle
  have he := le_antisymm hle (speed_nonneg S l)
  have ha := change_fix he
  obtain ⟨hc,hf⟩ := ih (by rw [flip_act,hw,ha])
  constructor
  · intro s hs
    rw [F.last w hi s hs,F.last w hi 0 le_rfl,hc s hs]
    simp only [endParameter,hw,he,neg_zero,zero_mul]
  rw [F.last w hi 0 le_rfl,LinearMap.comp_apply,hf]
  exact F.fixed_end _ _ (by rw [F.changes,ha])

end AreaOperators
end ClassicalFPP.SectionEight
