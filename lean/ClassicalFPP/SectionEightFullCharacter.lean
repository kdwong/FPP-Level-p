import ClassicalFPP.SectionEightScalarRow
import ClassicalFPP.CompactCharacterHighest

/-! The determinant differential on a full retained interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains
open SectionSix RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) n t) (C : StarCoordinates D n)

include L in
theorem weight_trace (H : D.h) :
    C.weight m H = ((t : ℂ) / 2) * ∑ i, C.coords H i := by
  rw [← C.basis.sum_repr (C.weight m),LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [LinearMap.smul_apply,smul_eq_mul,C.basis_apply,StarCoordinates.weight,
    realCoordinateWeightMap_coefficients,(L.full_entry i).2]
  push_cast <;> rfl

variable [P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {μ : CompactType A} (hμ : D.IsHighestWeight μ (C.weight m))

include L hA hK hμ

theorem character_dimension : μ.dim = 1 :=
  D.dim_eq_one_of_zero_on_coroots hA hK hμ
    (C.scalar_on_coroot (fun i ↦ (L.full_entry i).2))

/-- The exponent of the determinant is half the doubled entry, including
the two genuine characters of the connected cover. -/
theorem diagonal_action (H : D.h) (v : Fin μ.dim → ℂ) :
    P.compactRationalAction μ.action H.val v =
      (((t : ℂ) / 2) * ∑ i, C.coords H i) • v := by
  have hd : Module.finrank ℂ (Fin μ.dim → ℂ) = 1 := by
    simpa using L.character_dimension C hA hK hμ
  obtain ⟨u,hu,hw,_⟩ := (P.compactTypeGKModule_highest_iff hA D μ (C.weight m)).mp hμ
  have he : P.compactRationalAction μ.action H.val u = C.weight m H • u := hw H
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hd v
  rw [map_smul,he,L.weight_trace C,smul_comm]

/-- The element $[E,F]$ for the end root has two unit entries on the
active plane. Its eigenvalue is twice the determinant exponent. -/
theorem active_plane_action (H : D.h) (hH : ∑ i, C.coords H i = 2)
    (v : Fin μ.dim → ℂ) :
    P.compactRationalAction μ.action H.val v = (t : ℂ) • v := by
  rw [L.diagonal_action C hA hK hμ,hH,div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

end ClassicalFPP.SectionEight.Retains
