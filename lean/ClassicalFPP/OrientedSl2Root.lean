import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import Mathlib.Analysis.Complex.Basic

namespace ClassicalFPP

/-- For a generating $\mathfrak{sl}_2$ triple, an adjoint eigenvector
of either oriented half of the Cartan generator belongs to the
corresponding root line if its eigenvalue has positive real part. -/
theorem sl2_exists_smul_orientedRoot_of_lie
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H E F : L}
    (T : IsSl2Triple H E F) (hT : T.toLieSubalgebra ℂ = ⊤) (ε : Bool) (X : L)
    (eigenvalue : ℂ) (hpositive : 0 < eigenvalue.re)
    (h : ⁅(if ε then (1 / 2 : ℂ) else -1 / 2) • H, X⁆ = eigenvalue • X) :
    ∃ c : ℂ, X = c • (if ε then E else F) := by
  let u : ℂ := if ε then 1 / 2 else -1 / 2
  have hmem : X ∈ T.toLieSubalgebra ℂ := by rw [hT]; trivial
  obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [T.lie_e_f] at hX
  change ⁅u • H, X⁆ = eigenvalue • X at h
  rw [hX, smul_lie, lie_add, lie_add, lie_smul, lie_smul, lie_smul,
    T.lie_h_e_smul ℂ, T.lie_lie_smul_f ℂ, lie_self] at h
  let B := TauCeti.basisOfIsSl2Triple T hT
  have hE : B 0 = E := TauCeti.basisOfIsSl2Triple_zero T hT
  have hF : B 1 = F := TauCeti.basisOfIsSl2Triple_one T hT
  have hH : B 2 = H := TauCeti.basisOfIsSl2Triple_two T hT
  rw [← hE, ← hF, ← hH] at h
  have ha : u * (a * 2) = eigenvalue * a := by
    simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using
      congrArg (B.coord 0) h
  have hb : -(u * (b * 2)) = eigenvalue * b := by
    simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using
      congrArg (B.coord 1) h
  have hc : eigenvalue * c = 0 := by
    simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using
      (congrArg (B.coord 2) h).symm
  have hpositive₀ : eigenvalue ≠ 0 := fun e ↦ by simpa [e] using hpositive
  have hpositive₁ : eigenvalue + 1 ≠ 0 := fun e ↦ by
    have he : eigenvalue = -1 := by linear_combination e
    rw [he] at hpositive
    norm_num at hpositive
  have hc₀ := (mul_eq_zero.mp hc).resolve_left hpositive₀
  cases ε
  · have haz : (eigenvalue + 1) * a = 0 := by
      dsimp [u] at ha
      linear_combination -ha
    have ha₀ := (mul_eq_zero.mp haz).resolve_left hpositive₁
    exact ⟨b, by simpa [ha₀, hc₀] using hX⟩
  · have hbz : (eigenvalue + 1) * b = 0 := by
      dsimp [u] at hb
      linear_combination -hb
    have hb₀ := (mul_eq_zero.mp hbz).resolve_left hpositive₁
    exact ⟨a, by simpa [hb₀, hc₀] using hX⟩

end ClassicalFPP
