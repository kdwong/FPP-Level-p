import AlgebraicFPP.UnitaryMatrixLine
import ClassicalFPP.SectionFourUnitaryCartanCoordinates

/-! Connectedness of the compact part of a standard unitary Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

private theorem block_line {g u : UnitaryCompactMatrixGroup p q} {z : ℂ}
    (ht : u.1.val = 1 + z • (g.1.val - 1))
    (hb : u.2.val = 1 + z • (g.2.val - 1)) :
    unitaryBlockDiagonal u.1.val u.2.val =
      1 + z • (unitaryBlockDiagonal g.1.val g.2.val - 1) := by
  have hn (i : Fin p) (j : Fin q) : Fin.castAdd q i ≠ Fin.natAdd p j := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at he
    omega
  have hn' (i : Fin q) (j : Fin p) := (hn j i).symm
  rw [ht,hb]
  apply Matrix.ext
  intro i j
  obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [unitaryBlockDiagonal,one_apply,hn,hn']

private theorem along_line (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (hk : C.blockCompactIdeal d ≤ RingHom.ker k.toRingHom)
    (x : ℂ ⊗[ℝ] A) (hx : x*x-x ∈ C.blockCompactIdeal d) :
    k x = unitaryCompactMatrixPoint C.compact 1 x := by
  let g₀ := C.compact.points (toConv k)
  have he : unitaryCompactMatrixPoint C.compact g₀ = k := by
    apply WithConv.toConv_injective
    apply C.compact.points.injective
    exact unitaryCompactMatrixPoint_points C.compact g₀
  refine (congrArg (fun f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ ↦ f x) he.symm).trans
    (unitary_line_constant g₀ _ (unitaryCompactMatrixPoint_continuous C.compact x) ?_)
  intro z u ht hb
  let f := unitaryCompactMatrixPoint C.compact u
  have h : C.blockCompactIdeal d ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,j,hij,rfl⟩
    have hm : k (C.compactCoordinateMatrix i j) = 0 :=
      hk (Ideal.subset_span ⟨i,j,hij,rfl⟩)
    have hn : i ≠ j := fun h ↦ hij (congrArg d.coordinateBlock h)
    change C.compactCoordinateMatrix.map k i j = 0 at hm
    change C.compactCoordinateMatrix.map (unitaryCompactMatrixPoint C.compact u) i j = 0
    rw [unitaryCompactCoordinateMatrix_eval] at hm
    rw [unitaryCompactCoordinateMatrix_eval,unitaryCompactMatrixPoint_points,block_line ht hb]
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_ne hn,
      g₀,hm,sub_zero,smul_zero,add_zero]
  have hu : f (x*x-x) = 0 := h hx
  rw [map_sub,map_mul,sub_eq_zero] at hu
  exact hu

include Q in
/-- The complex compact Levi is connected for every ordered block decomposition,
including decompositions with an empty compact factor. -/
theorem connected (z : B) (hz : z*z = z) : z = 0 ∨ z = 1 := by
  obtain ⟨x,rfl⟩ := Q.restriction_surjective z
  have hx : x*x-x ∈ C.blockCompactIdeal d := by
    rw [← Q.restriction_kernel]
    change Q.restriction (x*x-x) = 0
    rw [map_sub,map_mul,hz,sub_self]
  have h (k : B →ₐ[ℂ] ℂ) :
      k (Q.restriction x) = unitaryCompactMatrixPoint C.compact 1 x := by
    refine along_line (C := C) (d := d) (k.comp Q.restriction.toAlgHom) ?_ x hx
    rw [← Q.restriction_kernel]
    intro y hy
    change Q.restriction y = 0 at hy
    change k (Q.restriction y) = 0
    rw [hy,map_zero]
  let ε := Bialgebra.counitAlgHom ℂ B
  have ht : ε (Q.restriction x) * (ε (Q.restriction x) - 1) = 0 := by
    rw [mul_sub,mul_one,← map_mul,hz,sub_self]
  rcases mul_eq_zero.mp ht with h₀|h₁
  · exact .inl (Q.leviPairPresentation.separates _ _ fun k ↦
      (h k).trans ((h ε).symm.trans (h₀.trans (map_zero k).symm)))
  exact .inr (Q.leviPairPresentation.separates _ _ fun k ↦
    (h k).trans ((h ε).symm.trans ((sub_eq_zero.mp h₁).trans (map_one k).symm)))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
