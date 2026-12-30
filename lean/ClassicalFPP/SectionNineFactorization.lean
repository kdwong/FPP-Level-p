import ClassicalFPP.SectionNineOrdering
import ClassicalFPP.SectionNineInertia

/-! Lemma 9.1. Factorization at a spectral gap, including singular internal factors. -/
noncomputable section
namespace ClassicalFPP.SectionNine
open RankOneTransition

variable {n : ℕ}
local notation "I" => Fin (n+1)
set_option autoImplicit false
variable {ν : Fin (n + 1) → ℝ} {d : ℝ} (G : Gap ν d)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parameter ν + t z in the ordering σ, evaluated on the simple
coroot at the exchange taking the preceding ordering to σ. -/
def exchangeParameter (σ : Equiv.Perm I) (i : Fin n) (t : ℝ) : ℝ :=
  ν (σ i.succ) - ν (σ i.castSucc) +
    (G.direction (σ i.succ) - G.direction (σ i.castSucc)) * t

/-- The action of the normalized intertwiners on a fixed real multiplicity
space. The diagonal map kills the central direction in the traceless case.
Composition is required only for length-increasing simple exchanges. -/
structure Intertwiners (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  diagonal : (I → ℝ) →ₗ[ℝ] V
  faithful : ∀ x, (∑ i, x i) = 0 → diagonal x = 0 → x = 0
  R : Fin n → Module.End ℝ V
  involutive (i : Fin n) : Function.Involutive (R i)
  permutes (i : Fin n) (x : I → ℝ) : R i (diagonal x) = diagonal (x ∘ adjacent i)
  A : Equiv.Perm I → ℝ → Module.End ℝ V
  identity (t : ℝ) : 0 ≤ t → A (Equiv.refl _) t = LinearMap.id
  simple (σ : Equiv.Perm I) (i : Fin n) (hi : σ i.succ < σ i.castSucc)
      (t : ℝ) (ht : 0 ≤ t) :
    A σ t = (operator (R i) d (exchangeParameter G σ i t)).comp
      (A ((adjacent i).trans σ) t)

namespace Intertwiners
variable {G} (F : Intertwiners G V)

private theorem permuted (σ : Equiv.Perm I) (i : Fin n) :
    F.R i (F.diagonal (G.direction ∘ (adjacent i).trans σ)) =
      F.diagonal (G.direction ∘ σ) := by
  rw [F.permutes]
  apply congrArg F.diagonal
  funext j
  exact congrArg (G.direction ∘ σ) (adjacent_involutive i j)

/-- Every ordering preserving velocity blocks has constant normalized
operator and fixes the separating vector. -/
theorem internal (hanti : Antitone ν) (σ : Equiv.Perm I) (hσ : G.direction ∘ σ = G.direction) :
    (∀ t, 0 ≤ t → F.A σ t = F.A σ 0) ∧
      F.A σ 0 (F.diagonal G.direction) = F.diagonal G.direction := by
  revert hσ
  apply permutation_induction (fun π ↦ G.direction ∘ π = G.direction →
    (∀ t, 0 ≤ t → F.A π t = F.A π 0) ∧
      F.A π 0 (F.diagonal G.direction) = F.diagonal G.direction) _ _ σ
  · intro _
    exact ⟨fun t ht ↦ (F.identity t ht).trans (F.identity 0 le_rfl).symm,
      by rw [F.identity 0 le_rfl]; rfl⟩
  intro π i hi ih hπ
  have hi' : G.direction i.succ = G.direction i.castSucc := by
    exact le_antisymm (G.grade_mono (hanti Fin.castSucc_lt_succ.le))
      (by rw [← congrFun hπ i.castSucc, ← congrFun hπ i.succ]
          exact G.grade_mono (hanti hi.le))
  have hswap : G.direction ∘ adjacent i = G.direction := by
    funext j
    rcases eq_or_ne j i.castSucc with rfl | hj
    · simp [adjacent, hi']
    rcases eq_or_ne j i.succ with rfl | hj'
    · simp [adjacent, hi']
    exact congrArg G.direction (Equiv.swap_apply_of_ne_of_ne hj hj')
  have hπ' : G.direction ∘ (adjacent i).trans π = G.direction :=
    (congrArg (fun f ↦ f ∘ adjacent i) hπ).trans hswap
  obtain ⟨hconst, hfix⟩ := ih hπ'
  have he : G.direction (π i.succ) = G.direction (π i.castSucc) :=
    (congrFun hπ _).trans (hi'.trans (congrFun hπ _).symm)
  constructor
  · intro t ht
    rw [F.simple π i hi t ht, F.simple π i hi 0 le_rfl, hconst t ht]
    simp only [exchangeParameter, he, sub_self, zero_mul]
  · rw [F.simple π i hi 0 le_rfl, LinearMap.comp_apply, hfix]
    exact fixed (by rw [F.permutes, hswap])

/-- An arbitrary ordering factors into a fixed internal operator followed
by exchanges with strictly positive velocity and initial parameter greater
than d. The limiting permutation is determined on the separating vector. -/
theorem factorization (hν : Antitone ν) (σ : Equiv.Perm I) :
    ∃ (B : Module.End ℝ V) (es : List (Exchange V)),
      B (F.diagonal G.direction) = F.diagonal G.direction ∧
      reflections es (F.diagonal G.direction) = F.diagonal (G.direction ∘ σ) ∧
      ∀ t, 0 ≤ t → F.A σ t = (exchanges es t).comp B := by
  have hz : Antitone G.direction := G.grade_mono.comp_antitone hν
  apply ordering_induction G.direction hz (fun π ↦
    ∃ (B : Module.End ℝ V) (es : List (Exchange V)),
      B (F.diagonal G.direction) = F.diagonal G.direction ∧
      reflections es (F.diagonal G.direction) = F.diagonal (G.direction ∘ π) ∧
      ∀ t, 0 ≤ t → F.A π t = (exchanges es t).comp B) _ _ σ
  · intro π hπ
    obtain ⟨ht, he⟩ := F.internal hν π hπ
    exact ⟨F.A π 0, [], he, by rw [hπ]; rfl, ht⟩
  intro π i hi ih
  have hinv : π i.succ < π i.castSucc := lt_of_not_ge fun h ↦ hi.not_ge (hz h)
  let E : Exchange V :=
    ⟨F.R i, F.involutive i, d, ν (π i.succ) - ν (π i.castSucc),
      G.direction (π i.succ) - G.direction (π i.castSucc), G.nonneg,
      G.separated hi, sub_pos.mpr hi⟩
  obtain ⟨B, es, hB, he, ht⟩ := ih
  refine ⟨B, E :: es, hB, ?_, fun t h ↦ ?_⟩
  · change F.R i (reflections es (F.diagonal G.direction)) = _
    rw [he, F.permuted]
  · rw [F.simple π i hinv t h, ht t h]
    rfl

end Intertwiners
end ClassicalFPP.SectionNine
