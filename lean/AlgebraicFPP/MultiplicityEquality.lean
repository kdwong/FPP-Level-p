import SharedGK.MultiplicitySpaces.MultiplicitySpaces
import AlgebraicFPP.HermitianRadical

/-! Dimension bounds and equality cases of the multiplicity signature inequalities. -/

noncomputable section

open Module

namespace ClassicalFPP

set_option autoImplicit false
set_option maxHeartbeats 350000

/-- The two indices of a possibly singular restriction have sum at
most the dimension of the subspace. -/
theorem inertia_sum_le_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hb : b.IsSymm)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] :
    (inertia b S).1 + (inertia b S).2 ≤ finrank ℂ S := by
  obtain ⟨K, _, _, _, he⟩ := exists_hermitian_projection hb S
  rw [← he]
  exact Submodule.finrank_le K

namespace ABPTV

variable {U V W X M N : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {F : N →ₗ[ℂ] V →ₗ[ℂ] X}
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ}
  {I J : Submodule ℂ X}

/-- The same multiplicity forms work for any larger ambient subspace. -/
theorem MultiplicityInequalities.mono [FiniteDimensional ℂ N]
    (c : MultiplicityInequalities E F b h I) (hIJ : I ≤ J) :
    MultiplicityInequalities E F b h J := by
  refine ⟨c.1, c.2.1, ?_⟩
  intro m n hm hn
  obtain ⟨hs, ht, hle, _⟩ := c.2.2 m n hm hn
  have h₁ : copiesIn F I ≤ copiesIn F J := fun _ hf x ↦ hIJ (hf x)
  have h₂ : copiesIn F J ≤ ⊤ := le_top
  exact ⟨hs, ht, hle.trans (inertia_mono (Submodule.inclusion h₁)
      (Submodule.inclusion_injective h₁) (fun _ ↦ rfl)),
    inertia_mono (Submodule.inclusion h₂) (Submodule.inclusion_injective h₂) (fun _ ↦ rfl)⟩

variable [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
  {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}

/-- A nondegenerate inducing multiplicity form gives a dimension bound
already on those copies contained in the specified layer. -/
theorem MultiplicityInequalities.finrank_le_copiesIn
    (c : MultiplicityInequalities E F b h I)
    (hm : IsMultiplicityForm E b m) (hnd : m.SeparatingRight) :
    finrank ℂ M ≤ finrank ℂ (copiesIn F I) := by
  obtain ⟨n, hn⟩ := c.2.1
  obtain ⟨hs, ht, hle, _⟩ := c.2.2 m n hm hn
  rw [← inertia_add_eq_finrank hs hnd]
  exact (Nat.add_le_add hle.1 hle.2).trans (inertia_sum_le_finrank ht _)

/-- If the two multiplicities agree, the layer contains every ambient
copy. Both inequalities in (1) are then equalities for every permitted
choice of positive reference forms. -/
theorem MultiplicityInequalities.eq_of_finrank_eq
    (c : MultiplicityInequalities E F b h I) (hm : IsMultiplicityForm E b m)
    (hnd : m.SeparatingRight) (hd : finrank ℂ M = finrank ℂ N) :
    copiesIn F I = ⊤ ∧
      ∀ n, IsMultiplicityForm F h n →
        inertia m ⊤ = inertia n (copiesIn F I) ∧ inertia n (copiesIn F I) = inertia n ⊤ := by
  have htop : copiesIn F I = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (hd.ge.trans (c.finrank_le_copiesIn hm hnd)))
  refine ⟨htop, ?_⟩
  intro n hn
  obtain ⟨hs, ht, hle, hle'⟩ := c.2.2 m n hm hn
  have h₁ := (hle.trans hle').1
  have h₂ := (hle.trans hle').2
  have hsum := (inertia_add_eq_finrank hs hnd).trans hd
  have hbound := inertia_sum_le_finrank ht (⊤ : Submodule ℂ N)
  rw [finrank_top] at hbound
  rw [htop]
  exact ⟨Prod.ext (by omega) (by omega), rfl⟩

end ABPTV
end ClassicalFPP
