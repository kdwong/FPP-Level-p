import ClassicalFPP.CompactTorusPoints
import Mathlib.Algebra.BigOperators.Pi

noncomputable section

namespace ClassicalFPP.CompactTorus

variable (d : Type*) [Fintype d]

/-- A Laurent-algebra homomorphism is determined by the coordinate characters. -/
theorem laurentAlgHom_ext_coordinates [DecidableEq d]
    {f g : AddMonoidAlgebra ℂ (d → ℤ) →ₐ[ℂ] ℂ}
    (h : ∀ i, f (AddMonoidAlgebra.single (Pi.single i 1) 1) =
      g (AddMonoidAlgebra.single (Pi.single i 1) 1)) : f = g := by
  let F := (AddMonoidAlgebra.lift ℂ ℂ (d → ℤ)).symm f
  let G := (AddMonoidAlgebra.lift ℂ ℂ (d → ℤ)).symm g
  apply (AddMonoidAlgebra.lift ℂ ℂ (d → ℤ)).symm.injective
  apply MonoidHom.ext
  intro m
  change F (.ofAdd m.toAdd) = G (.ofAdd m.toAdd)
  refine Pi.single_induction (fun n : d → ℤ ↦ F (.ofAdd n) = G (.ofAdd n)) m.toAdd ?_ ?_ ?_
  · exact F.map_one.trans G.map_one.symm
  · intro m n hm hn
    change F (.ofAdd m * .ofAdd n) = G (.ofAdd m * .ofAdd n)
    rw [F.map_mul, G.map_mul, hm, hn]
  · intro i n
    have hn : Multiplicative.ofAdd (Pi.single i n : d → ℤ) =
        (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : d → ℤ)) ^ n := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_zpow]
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hn, F.map_zpow, G.map_zpow]
    congr 1
    exact h i

/-- Unit-modulus coordinate characters are evaluations at a compact-torus element. -/
theorem exists_evaluation_of_norm_one [DecidableEq d]
    (f : AddMonoidAlgebra ℂ (d → ℤ) →ₐ[ℂ] ℂ)
    (h : ∀ i, ‖f (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ = 1) :
    ∃ t : UnitAddTorus d, evaluation d t = f := by
  let c : d → Circle := fun i ↦ ⟨f (AddMonoidAlgebra.single (Pi.single i 1) 1), by
    simpa [Submonoid.unitSphere] using h i⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let t : UnitAddTorus d := fun i ↦ e.symm (c i)
  refine ⟨t, laurentAlgHom_ext_coordinates d (fun i ↦ ?_)⟩
  rw [evaluation_single, one_mul, UnitAddTorus.mFourier_single, fourier_one]
  change (AddCircle.toCircle (e.symm (c i)) : ℂ) = (c i : ℂ)
  simpa only [e, AddCircle.homeomorphCircle_apply] using
    congrArg (fun z : Circle ↦ (z : ℂ)) (e.apply_symm_apply (c i))

end ClassicalFPP.CompactTorus
