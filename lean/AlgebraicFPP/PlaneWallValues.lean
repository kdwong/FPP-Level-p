import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHolomorphic

/-! The scalar of a forward exchange, including a fixed factor that
may have a kernel away from equality. -/
noncomputable section
open Representation Langlands.RealCoveringGroups Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h v u : ℝ}
    {j i k : Fin r} {D : LocalOperator}

namespace LocalOperator

/-- The two possibilities for the meromorphic scalar, with an actual
analytic germ at the specified real parameter. -/
def ForwardValue (D : LocalOperator) (u : ℝ) :=
  D.AnalyticScalar u (fun _ ↦ 1) ∨ ∃ c > 0, D.AnalyticScalar u (ratio c)

theorem ForwardValue.affine (h : D.ForwardValue u)
    (φ : ℂ → ℂ) {z : ℂ} (ha : AnalyticAt ℂ φ z) (he : φ z = u) :
    ∃ f : ℂ → ℂ, D.AnalyticScalar u f ∧ AnalyticAt ℂ (f ∘ φ) z ∧
      ∀ v w, D.Value u v w ↔ w = (f ∘ φ) z • v := by
  have hex : ∃ f, D.AnalyticScalar u f :=
    h.elim (fun e ↦ ⟨_,e⟩) fun ⟨_,_,e⟩ ↦ ⟨_,e⟩
  obtain ⟨f,hf⟩ := hex
  refine ⟨f,hf,AnalyticAt.comp (by rw [he]; exact hf.1) ha,?_⟩
  intro v w
  rw [Function.comp_apply,he]
  exact hf.value v w

/-- At coincidence the continued scalar on the second branch is
minus one. In particular both branches are invertible. -/
theorem ForwardValue.at_zero (h : D.ForwardValue 0) :
    (∀ v w, D.Value 0 v w ↔ w = v) ∨ (∀ v w, D.Value 0 v w ↔ w = -v) := by
  rcases h with h|⟨c,hc,h⟩
  · left; intro v w; simpa using h.value v w
  right
  intro v w
  simpa [ratio_origin hc] using h.value v w

end LocalOperator

theorem ExchangeBranch.forward {a b : ℤ} (p : Planes m l x h)
    (e : ExchangeBranch l j i k D a b) (hu : 0 ≤ u) : D.ForwardValue u :=
  (e.analytic p hu).imp_right fun ⟨_,hc,ha⟩ ↦ ⟨_,hc,ha⟩

namespace SignedOrder
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin r)

private theorem weight_pair {p q : Idx} {y : Fin r → ℝ} (hd : p ≠ q)
    (ha : ax p = ax q) : w y p = -w y q := by
  rcases p with i|i <;> rcases q with k|k <;>
    simp only [Sum.elim,id] at ha <;> subst k <;> simp_all

theorem PlaneWall.forward {p q : Idx} {y : Fin r → ℝ} {a b : Grade r}
    (P : Planes m l x h) (f : Forward y a b) (hc : Crosses a b p q)
    (e : PlaneWall l j y p q D u) : D.ForwardValue u := by
  have h₁ : w y p ≤ w y q := f p q hc
  rcases e with ⟨_,rfl,_,_,he|he⟩|⟨he,rfl,z,he'⟩
  · exact he.forward P (sub_nonneg.mpr h₁)
  · exact he.forward P (sub_nonneg.mpr h₁)
  have hne : p ≠ q := fun h ↦ hc.1.ne (congrArg (w a.val) h)
  rw [weight_pair hne he] at h₁
  exact (he'.analytic P (show 0 ≤ w y q by linarith)).imp_right fun ⟨_,h₀,h₂⟩ ↦ ⟨_,h₀,h₂⟩

#print axioms PlaneWall.forward
#print axioms LocalOperator.ForwardValue.affine
#print axioms LocalOperator.ForwardValue.at_zero
end SignedOrder
end ClassicalFPP.SectionSeven
