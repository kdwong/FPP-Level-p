import AlgebraicFPP.Symplectic.IntertwiningFinite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite multiplicities on a tensor product with separate diagonal actions. -/

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.CompactMultiplicity

variable {K I J L U V W : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- It suffices that the operators of an admissible family occur among
the given operators, after an injective change of representation space. -/
theorem Admissible.of_inclusion {B : I → End K W} (hB : Admissible B)
    (C : J → End K U) (e : U →ₗ[K] W) (he : Function.Injective e)
    (h : ∀ i, ∃ j, ∀ u, e (C j u) = B i (e u)) : Admissible C := by
  classical
  choose s hs using h
  intro V _ _ _ A
  let T : maps A C →ₗ[K] maps (A ∘ s) B :=
    { toFun := fun f ↦ ⟨e.comp f.val, fun i v ↦
        (congrArg e (f.property (s i) v)).trans (hs i _)⟩
      map_add' := fun f g ↦ Subtype.ext (LinearMap.ext fun x ↦ map_add e (f.val x) (g.val x))
      map_smul' := fun a f ↦ Subtype.ext (LinearMap.ext fun x ↦ map_smul e a (f.val x)) }
  let := hB V (A ∘ s)
  exact FiniteDimensional.of_injective T fun _ _ hf ↦
    Subtype.ext (LinearMap.ext fun x ↦ he (LinearMap.congr_fun (congrArg Subtype.val hf) x))

/-- Suppose one of the given operators acts diagonally, with distinct
eigenvalues, on the first factor alone. If the operators acting on the
second factor alone form an admissible family, then the tensor product
is admissible. -/
theorem Admissible.tensor {B : I → End K W} (hB : Admissible B)
    (C : J → End K (U ⊗[K] W))
    (b : Basis L K U) (w : L → K) (hw : Function.Injective w)
    (a : End K U) (ha : ∀ l, a (b l) = w l • b l)
    (j : J) (hj : C j = TensorProduct.map a LinearMap.id)
    (h : ∀ i, ∃ t, C t = TensorProduct.map LinearMap.id (B i)) :
    Admissible C := by
  classical
  choose s hs using h
  intro V _ _ _ A
  let P (l : L) : U ⊗[K] W →ₗ[K] W :=
    (Finsupp.lapply l).comp (TensorProduct.equivFinsuppOfBasisLeft b).toLinearMap
  have hp (l : L) (u : U) (y : W) : P l (u ⊗ₜ[K] y) = b.repr u l • y :=
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b u y l
  have hdiag (l : L) (x : U ⊗[K] W) : P l (C j x) = w l • P l x := by
    rw [hj]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul u v =>
      have hcoord : (b.coord l).comp a = w l • b.coord l := by
        apply b.ext
        intro t
        rw [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply]
        by_cases ht : t = l
        · subst t; rfl
        · simp [Basis.coord_apply, ht]
      have eq : b.repr (a u) l = w l * b.repr u l := LinearMap.congr_fun hcoord u
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hp, hp, eq, mul_smul]
  have hother (l : L) (i : I) (x : U ⊗[K] W) : P l (C (s i) x) = B i (P l x) := by
    rw [hs]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v => rw [TensorProduct.map_tmul, LinearMap.id_apply, hp, hp, map_smul]
  let D : End K (Module.Dual K V) := (A j).dualMap
  let S := {l : L | D.HasEigenvalue (w l)}
  let e : S → D.Eigenvalues := fun l ↦ ⟨w l, l.property⟩
  let : Finite S := Finite.of_injective e (fun _ _ h ↦
    Subtype.ext (hw (congrArg Subtype.val h)))
  let _ := Fintype.ofFinite S
  have vanish (l : L) (hl : l ∉ S) (f : maps A C) (v : V) : P l (f.val v) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro φ
    let u := φ.comp ((P l).comp f.val)
    by_contra hn
    apply hl
    apply End.hasEigenvalue_of_hasEigenvector (x := u)
    refine ⟨End.mem_eigenspace_iff.mpr ?_, fun hu ↦ hn (LinearMap.congr_fun hu v)⟩
    apply LinearMap.ext
    intro x
    change φ (P l (f.val (A j x))) = w l • φ (P l (f.val x))
    rw [f.property j x, hdiag, map_smul]
  let : FiniteDimensional K (maps (A ∘ s) B) := hB V (A ∘ s)
  let T : maps A C →ₗ[K] (S → maps (A ∘ s) B) :=
    { toFun := fun f l ↦ ⟨(P l).comp f.val, fun i v ↦
        (congrArg (P l) (f.property (s i) v)).trans (hother l i _)⟩
      map_add' := fun f g ↦ funext fun l ↦
        Subtype.ext (LinearMap.ext fun x ↦ map_add (P l) (f.val x) (g.val x))
      map_smul' := fun a f ↦ funext fun l ↦
        Subtype.ext (LinearMap.ext fun x ↦ map_smul (P l) a (f.val x)) }
  refine FiniteDimensional.of_injective T ?_
  intro f g he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext l
  change P l (f.val x) = P l (g.val x)
  by_cases hl : l ∈ S
  · exact LinearMap.congr_fun (congrArg Subtype.val (congrFun he ⟨l, hl⟩)) x
  · rw [vanish l hl, vanish l hl]

end ClassicalFPP.CompactMultiplicity
