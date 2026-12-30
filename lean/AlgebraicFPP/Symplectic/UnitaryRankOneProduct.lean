import AlgebraicFPP.Symplectic.UnitaryRankOneSpectrum

/-! Invertibility of the complementary product on the entire compact multiplicity space. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)


local notation "V[" n "]" => Fin n → ℂ
local notation "M[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Compact restriction followed by projection of the two Lie actions.
On the lowest summand the operator is normalized to one. The vectors
from all summands span the target, including all multiplicities. -/
def ProjectedFactor (a b : Fin d.length) (r : Bool) (S : Finset (d.Pairs a))
    (t : Ray) {n : ℕ} (T : M[n]) : Prop :=
  ∃ (s z : Fin n → V[n]), Submodule.span ℂ (Set.range z) = ⊤ ∧
    ∀ j, T *ᵥ s j = z j ∨ ∃ u v, d.TransitionCoefficients a b r S t u v ∧
      T *ᵥ ((u : ℂ) • s j) = (v : ℂ) • z j

variable {d} {a b : Fin d.length} {r : Bool} {S : Finset (d.Pairs a)} {t : Ray} {n : ℕ}

theorem ProjectedFactor.isUnit {T : M[n]} (h : d.ProjectedFactor a b r S t T)
    (hd : d.IsValid) (flat : d.Flat a b r) (tests : d.RankOneTests a b r S t) :
    IsUnit T := by
  obtain ⟨s,z,span,proj⟩ := h
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective T.mulVecLin
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  rcases proj j with hj | ⟨u,v,hc,hj⟩
  · exact ⟨s j,hj⟩
  have hv : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc.nonzero hd flat tests).2
  exact ⟨(v : ℂ)⁻¹ • ((u : ℂ) • s j), by
    rw [map_smul, Matrix.mulVecLin_apply, hj, inv_smul_smul₀ hv]⟩

theorem complementary_det_ne_zero (hd : d.IsValid) (flat : d.Flat a b r)
    (tests : d.RankOneTests a b r S t) {B : M[n]}
    (fact : ∃ L : List M[n], B = L.prod ∧ ∀ T ∈ L, d.ProjectedFactor a b r S t T) :
    B.det ≠ 0 := by
  obtain ⟨L,rfl,hL⟩ := fact
  suffices h : IsUnit L.prod from ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  induction L with
  | nil => simp
  | cons T L ih =>
    rw [List.prod_cons]
    exact ((hL T (by simp)).isUnit hd flat tests).mul
      (ih fun U hU ↦ hL U (List.mem_cons_of_mem _ hU))

end ClassicalFPP.UnitaryBlockDatum
