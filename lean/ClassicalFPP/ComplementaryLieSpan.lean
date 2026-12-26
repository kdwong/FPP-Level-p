import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import ClassicalFPP.ParabolicLeviTensorPolynomial

noncomputable section

open LieModule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [LieModule.IsIrreducible ℂ g V]

/-- In an irreducible module for a sum of commuting Lie subalgebras,
any nonzero subspace stable under the first summand generates under
the second summand alone. -/
theorem lieSpan_eq_top_of_commuting_complement
    (K J : LieSubalgebra ℂ g) (hKJ : K.toSubmodule ⊔ J.toSubmodule = ⊤)
    (hcomm : ∀ x ∈ K, ∀ y ∈ J, ⁅x, y⁆ = 0)
    (S : Submodule ℂ V) (hS : S ≠ ⊥)
    (hstab : ∀ x ∈ K, ∀ v ∈ S, ⁅x, v⁆ ∈ S) :
    letI := LieRingModule.compLieHom V J.incl
    letI := LieModule.compLieHom V J.incl
    LieSubmodule.lieSpan ℂ J (S : Set V) = ⊤ := by
  letI := LieRingModule.compLieHom V J.incl
  letI := LieModule.compLieHom V J.incl
  let W := LieSubmodule.lieSpan ℂ J (S : Set V)
  have hk (x : g) (hx : x ∈ K) (v : V) (hv : v ∈ W) : ⁅x, v⁆ ∈ W := by
    change v ∈ LieSubmodule.lieSpan ℂ J (S : Set V) at hv
    induction hv using LieSubmodule.lieSpan_induction with
    | mem y hy =>
      exact LieSubmodule.subset_lieSpan (hstab x hx y hy)
    | zero =>
      rw [lie_zero]
      exact W.zero_mem
    | add y z _ _ hy hz =>
      rw [lie_add]
      exact W.add_mem hy hz
    | smul a y _ hy =>
      rw [lie_smul]
      exact W.smul_mem a hy
    | lie y v _ hv =>
      change ⁅x, ⁅(y : g), v⁆⁆ ∈ W
      rw [leibniz_lie, hcomm x hx y y.property, zero_lie, zero_add]
      exact W.lie_mem (x := y) hv
  let U : LieSubmodule ℂ g V :=
    { W.toSubmodule with
      lie_mem := fun {x v} hv ↦ by
        have hx : x ∈ K.toSubmodule ⊔ J.toSubmodule :=
          hKJ.symm ▸ Submodule.mem_top
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        rw [add_lie]
        exact W.add_mem (hk y hy v hv) (W.lie_mem (x := (⟨z, hz⟩ : J)) hv) }
  have hu : U ≠ ⊥ := by
    intro h
    apply hS
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x ∈ U := LieSubmodule.subset_lieSpan hx
    have hxbot : x ∈ (⊥ : LieSubmodule ℂ g V) := h ▸ hx'
    exact hxbot
  letI : Nontrivial U := (LieSubmodule.nontrivial_iff_ne_bot ℂ g V).mpr hu
  have ht : U = ⊤ := U.eq_top_of_isIrreducible ℂ g V
  apply LieSubmodule.toSubmodule_injective
  exact congrArg (fun Y : LieSubmodule ℂ g V ↦ Y.toSubmodule) ht


/-- A linear map commuting with the second summand and vanishing on
a nonzero subspace stable under the first summand vanishes everywhere. -/
theorem linearMap_eq_zero_of_commuting_complement
    (K J : LieSubalgebra ℂ g) (hKJ : K.toSubmodule ⊔ J.toSubmodule = ⊤)
    (hcomm : ∀ x ∈ K, ∀ y ∈ J, ⁅x, y⁆ = 0)
    (S : Submodule ℂ V) (hS : S ≠ ⊥)
    (hstab : ∀ x ∈ K, ∀ v ∈ S, ⁅x, v⁆ ∈ S)
    (F : Module.End ℂ V) (hF : ∀ x ∈ J, ∀ v, F ⁅x, v⁆ = ⁅x, F v⁆)
    (hFS : S ≤ F.ker) :
    F = 0 := by
  letI := LieRingModule.compLieHom V J.incl
  letI := LieModule.compLieHom V J.incl
  let U : LieSubmodule ℂ J V :=
    { F.ker with
      lie_mem := fun {x v} hv ↦ by
        have h := LinearMap.mem_ker.mp hv
        apply LinearMap.mem_ker.mpr
        change F ⁅(x : g), v⁆ = 0
        rw [hF x x.property, h, lie_zero] }
  have hle : LieSubmodule.lieSpan ℂ J (S : Set V) ≤ U :=
    LieSubmodule.lieSpan_le.mpr hFS
  have ht := lieSpan_eq_top_of_commuting_complement K J hKJ hcomm S hS hstab
  rw [ht] at hle
  exact LinearMap.ext (fun v ↦ LinearMap.mem_ker.mp (hle (LieSubmodule.mem_top v)))



/-- The eigenvalues of the first summand on an irreducible module
already occur on every nonzero finite-dimensional submodule for that summand. -/
theorem hasEigenvalue_of_commuting_complement
    (K J : LieSubalgebra ℂ g) (hKJ : K.toSubmodule ⊔ J.toSubmodule = ⊤)
    (hcomm : ∀ x ∈ K, ∀ y ∈ J, ⁅x, y⁆ = 0)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : K →ₗ⁅ℂ⁆ Module.End ℂ W) (f : W →ₗ[ℂ] V) (hf : f ≠ 0)
    (hinter : ∀ (x : K) w, f (A x w) = ⁅(x : g), f w⁆)
    (x : K) (z : ℂ) (hz : (LieModule.toEnd ℂ g V x).HasEigenvalue z) :
    (A x).HasEigenvalue z := by
  let B := LieModule.toEnd ℂ g V (x : g)
  let p := (A x).charpoly
  let F : Module.End ℂ V := Polynomial.aeval B p
  have hstab : ∀ y ∈ K, ∀ v ∈ f.range, ⁅y, v⁆ ∈ f.range := by
    intro y hy v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    exact LinearMap.mem_range.mpr ⟨A ⟨y, hy⟩ w, hinter ⟨y, hy⟩ w⟩
  have hkill : f.range ≤ F.ker := by
    intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    have h := endomorphism_aeval_intertwines f (A x) B (hinter x) p w
    rw [show Polynomial.aeval (A x) p = 0 from (A x).aeval_self_charpoly] at h
    exact LinearMap.mem_ker.mpr (by simpa only [LinearMap.zero_apply, map_zero] using h.symm)
  have hF : ∀ y ∈ J, ∀ v, F ⁅y, v⁆ = ⁅y, F v⁆ := by
    intro y hy v
    exact (endomorphism_aeval_intertwines (LieModule.toEnd ℂ g V y) B B
      (fun w ↦ by
        change ⁅y, ⁅(x : g), w⁆⁆ = ⁅(x : g), ⁅y, w⁆⁆
        rw [leibniz_lie, ← lie_skew y (x : g), hcomm x x.property y hy, neg_zero,
          zero_lie, zero_add]) p v).symm
  have hzero : F = 0 := linearMap_eq_zero_of_commuting_complement K J hKJ hcomm
    f.range (fun he ↦ hf (LinearMap.range_eq_bot.mp he)) hstab F hF hkill
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he := Module.End.aeval_apply_of_hasEigenvector (f := B) (p := p) hv
  change F v = p.eval z • v at he
  rw [hzero, LinearMap.zero_apply] at he
  have hr : p.IsRoot z := (smul_eq_zero.mp he.symm).resolve_right hv.2
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly (A x) z).mpr hr

end ClassicalFPP



