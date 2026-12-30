import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower

/-! Continuity of the matrix coefficients of a symmetric power. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

/-- The finite multilinear expansion used for smooth symmetric powers
also proves continuity of every symmetric-power matrix coefficient. -/
theorem symmetricPower_continuous_coefficients
    {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V)
    (hρ : ∀ (v : V) (φ : Module.Dual ℂ V), Continuous (fun g ↦ φ (ρ g v)))
    (k : ℕ) (R : Representation ℂ G (Sym[ℂ]^k V))
    (hR : ∀ g (x : Fin k → V), R g (SymmetricPower.tprod ℂ x) =
      SymmetricPower.tprod ℂ (ρ g ∘ x))
    (v : Sym[ℂ]^k V) (φ : Module.Dual ℂ (Sym[ℂ]^k V)) :
    Continuous (fun g ↦ φ (R g v)) := by
  classical
  let b := Module.finBasis ℂ V
  have hv : v ∈ Submodule.span ℂ (Set.range (SymmetricPower.tprod ℂ (ι := Fin k) (M := V))) := by
    rw [SymmetricPower.span_tprod_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun v _ ↦ Continuous (fun g ↦ φ (R g v))) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, rfl⟩
    let C := φ.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin k) (M := V))
    have he : (fun g : G ↦ φ (R g (SymmetricPower.tprod ℂ x))) =
        fun g ↦ ∑ a : Fin k → Fin (Module.finrank ℂ V),
          (∏ i, b.coord (a i) (ρ g (x i))) * C (b ∘ a) := by
      funext g
      rw [hR]
      change C (fun i ↦ ρ g (x i)) = _
      have hx : (fun i ↦ ρ g (x i)) = fun i ↦ ∑ j, b.coord j (ρ g (x i)) • b j :=
        funext fun i ↦ (b.sum_repr (ρ g (x i))).symm
      rw [hx, C.map_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact C.map_smul_univ _ _
    rw [he]
    apply continuous_finsetSum
    intro a _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    exact hρ (x i) (b.coord (a i))
  · simpa only [map_zero] using (continuous_const : Continuous (fun _ : G ↦ (0 : ℂ)))
  · intro x y _ _ hx hy
    exact (hx.add hy).congr (fun g ↦ by
      change φ (R g x) + φ (R g y) = φ (R g (x + y))
      rw [map_add, map_add])
  · intro c x _ hx
    exact ((continuous_const : Continuous (fun _ : G ↦ c)).smul hx).congr (fun g ↦ by
      change c • φ (R g x) = φ (R g (c • x))
      rw [map_smul, map_smul])

end ClassicalFPP
