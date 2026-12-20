import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberAssembly

/-! The residual rows and columns of the actual ordinary compact
matrix, without restricting the paired orthogonal factors. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {R : Type} [CommRing R] [Algebra ℝ R]

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})

/-- A residual split-axis fiber consists of its single original axis. -/
theorem centralSplitAxis_residual_fiber (i k : Fin n)
    (hi : s ≤ i.val ∧ i.val < n - s)
    (hik : centralSplitAxis s hs k = centralSplitAxis s hs i) : k = i := by
  have haxis : s ≤ (centralSplitAxis s hs i).val := by
    simp only [centralSplitAxis, dif_pos hi.2]
    exact hi.1
  obtain hk | ⟨hk, hpaired⟩ :=
    (centralSplitAxis_eq_iff s hs (centralSplitAxis s hs i) k).mp hik
  · apply Fin.ext
    have hv := congrArg Fin.val hk
    simpa only [centralSplitAxisRepresentative, centralSplitAxis,
      dif_pos hi.2] using hv
  · omega

/-- On every residual axis the assembled matrix has only its diagonal
entry. All paired factors remain arbitrary. -/
theorem centralFiberAssembly_residual_row
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (i k : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    centralOrdinaryCompactFiberAssembly s hs F i k =
      if i = k then centralOrdinaryCompactFiberAssembly s hs F i i else 0 := by
  by_cases hik : i = k
  · subst k
    rw [if_pos rfl]
  · rw [if_neg hik]
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change Matrix.blockDiagonal' F (e.symm i) (e.symm k) = 0
    apply Matrix.blockDiagonal'_apply_ne
    have haxis : centralSplitAxis s hs i ≠ centralSplitAxis s hs k := by
      intro h
      exact hik (centralSplitAxis_residual_fiber s hs i k hi h.symm).symm
    simpa only [e, Equiv.sigmaFiberEquiv] using haxis

/-- The corresponding residual column has the same diagonal support. -/
theorem centralFiberAssembly_residual_column
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (i k : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    centralOrdinaryCompactFiberAssembly s hs F k i =
      if k = i then centralOrdinaryCompactFiberAssembly s hs F i i else 0 := by
  by_cases hki : k = i
  · subst k
    rw [if_pos rfl]
  · rw [if_neg hki]
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change Matrix.blockDiagonal' F (e.symm k) (e.symm i) = 0
    apply Matrix.blockDiagonal'_apply_ne
    have haxis : centralSplitAxis s hs k ≠ centralSplitAxis s hs i := by
      intro h
      exact hki (centralSplitAxis_residual_fiber s hs i k hi h)
    simpa only [e, Equiv.sigmaFiberEquiv] using haxis

end ClassicalFPP.SectionFour
