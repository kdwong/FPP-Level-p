import ClassicalFPP.SectionEightDiagonalRoots
import AlgebraicFPP.StarLattice

/-! The adjoint spectrum on the compact coordinate axes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "o₀" => opposite (n := n)
local notation "M" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))
local notation "E" i:arg => ((C.axes i).val.val : 𝔤)
local notation "B" => killingForm ℂ (𝔤)

/-- The eigenvalues of the adjoint action of one compact coordinate
axis are integers. No compact covering hypothesis is required. -/
theorem compact_axis_integral (i : Fin n) :
    (⨆ m : ℤ, (LieAlgebra.ad ℂ (𝔤) (E i)).eigenspace (1 * (m : ℂ))) = ⊤ := by
  let T := C.chamber C.order
  let H := T.embed (C.axes i)
  let a : Fin n → ℤ := Pi.single i 1
  let u : (J) → ℤ := Sum.elim a (-a)
  have hu (k : J) : T.weights k H = (u k : ℂ) := by
    change C.weights k (T.embed.symm (T.embed (C.axes i))) = _
    rw [T.embed.symm_apply_apply]
    cases k with
    | inl j =>
      change C.basis j (C.axes i) = (a j : ℂ)
      unfold a
      rw [C.basis_axes,Pi.single_apply]
      by_cases h : i = j
      · subst j; simp
      · simp [h,Ne.symm h]
    | inr j =>
      change -(C.basis j (C.axes i)) = ((-a j : ℤ) : ℂ)
      unfold a
      rw [C.basis_axes,Pi.single_apply]
      by_cases h : i = j
      · subst j; simp
      · simp [h,Ne.symm h]
  have he := congrArg LieSubmodule.toSubmodule
    (LieModule.iSup_genWeightSpace_eq_top' ℂ T.cartan.h (𝔤))
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at he
  apply top_unique
  rw [← he]
  refine iSup_le fun α X hX ↦ ?_
  have hz : ∃ m : ℤ, α H = 1 * (m : ℂ) := by
    by_cases h : (α : T.cartan.h → ℂ) = 0
    · exact ⟨0,by simpa using congrFun h H⟩
    let β : T.cartan.h.root := ⟨α,by simpa [LieSubalgebra.root] using
      (show α.IsNonZero from h)⟩
    obtain ⟨j,k,_,hk⟩ := T.root_entries β
    refine ⟨u j - u k,?_⟩
    change T.cartan.rootSystem.root β H = _
    rw [hk,LinearMap.sub_apply,hu,hu,Int.cast_sub,one_mul]
  obtain ⟨m,hm⟩ := hz
  apply Submodule.mem_iSup_of_mem m
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H.val,X⁆ = (1 * (m : ℂ)) • X
  exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX H).trans
    (congrArg (· • X) hm)

end StarCoordinates

end ClassicalFPP.SectionEight
