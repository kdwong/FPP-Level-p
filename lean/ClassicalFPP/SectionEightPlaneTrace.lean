import ClassicalFPP.SectionEightSplitHeights
import ClassicalFPP.SectionEightDiagonalBasis
import ClassicalFPP.SectionEightEndTriple

/-! The modular trace in the diagonal Cartan obtained by splitting
the quaternionic planes. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)

theorem basis_element (y : Fin n → ℝ) (i : Fin n) :
    T.basis i (T.element y) = (y i : ℂ) := by
  rw [T.basis_apply,element,T.embed.symm_apply_apply,C.diagonalElement_apply]

theorem basis_coroot (a b i : Fin n) :
    T.basis i (T.embed (C.planeCoroot a b)) =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  rw [T.basis_apply,T.embed.symm_apply_apply,C.basis_apply,StarCoordinates.planeCoroot,
    C.coords.apply_symm_apply,Pi.add_apply,Pi.single_apply,Pi.single_apply]

theorem plane_trace (hd : n = 2*r + δ) (hδ : δ ≤ 1) (j : Fin r) :
    (∑ α ∈ Finset.univ.filter (fun α : T.cartan.h.root ↦
      0 < (α.val (T.element (splitHeight r))).re),
        α.val (T.embed (C.planeCoroot (planeFirst hd j) (planeSecond hd j)))) =
      4 * (2 * ((r:ℂ) - 1 - j.val) + 1/2 + δ) := by
  exact plane_root_sum T.basis (T.element (splitHeight r)) T.cartan.rootSystem.root T.root_range
    T.cartan.rootSystem.root.injective hd hδ
    (fun i ↦ by rw [T.basis_element,Complex.ofReal_re]) _ j (T.basis_coroot _ _)

end ClassicalFPP.SectionEight.DiagonalChamber
