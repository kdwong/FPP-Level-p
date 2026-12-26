import ClassicalFPP.HighestGradingCoinvariants
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Lie.TensorProduct

/-! The highest coefficient of an equivariant projection.
The proof uses generation under the negative root spaces, so there is
no choice of an orthogonal complement or of an invariant inner product. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
open ClassicalFPP.LieCochain
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V W E : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieModule.IsIrreducible ℂ L V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    [LieModule.IsIrreducible ℂ L W]
    [AddCommGroup E] [Module ℂ E] [LieRingModule L E]

/-- A homogeneous triangular decomposition at one grading element. -/
structure Grading (n b : LieSubalgebra ℂ L) (H : L) : Prop where
  complementary : n.toSubmodule ⊔ b.toSubmodule = ⊤
  negative : n.toSubmodule ≤ ⨆ a : {z : ℂ // 0 < z.re},
    (LieModule.toEnd ℂ L L H).eigenspace (-a.val)
  normalizes : ∀ X ∈ n, ⁅H, X⁆ ∈ n

/-- An eigenvector for the Borel subalgebra of specified grading. -/
structure TopVector (b : LieSubalgebra ℂ L) (H : L) (z : ℂ) (v : V) : Prop where
  ne : v ≠ 0
  weight : ⁅H, v⁆ = z • v
  line : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v

namespace Grading

variable {n b : LieSubalgebra ℂ L} {H : L} (D : Grading n b H)
    {z t : ℂ} {v : V} {w : W}

include D

/-- Projection on the highest line annihilates all negative root images. -/
theorem dual_vector (hw : TopVector b H t w) :
    ∃ f : Dual ℂ W, f w = 1 ∧ (∀ X ∈ n, ∀ u, f ⁅X, u⁆ = 0) ∧
      ∀ u, f ⁅H, u⁆ = t * f u := by
  let a := fun s : {z : ℂ // 0 < z.re} ↦ s.val
  let N := actionCoinvariantRelations
    ((LieModule.toEnd ℂ L W).toLinearMap.comp n.incl.toLinearMap)
  have hne : N.mkQ w ≠ 0 := highestEigenline_quotient_ne_zero n b D.complementary H a
    D.negative t w hw.ne hw.weight hw.line (fun s ↦ s.property.le) n a
    (fun s ↦ s.property) D.negative
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let f : Dual ℂ W := g.comp N.mkQ
  have hf (X : L) (hX : X ∈ n) (u : W) : f ⁅X,u⁆ = 0 := by
    have hm : ⁅X,u⁆ ∈ N := Submodule.mem_iSup_of_mem (⟨X,hX⟩ : n)
      (show ⁅X,u⁆ ∈ LinearMap.range
        (((LieModule.toEnd ℂ L W).toLinearMap.comp n.incl.toLinearMap) ⟨X,hX⟩) from ⟨u,rfl⟩)
    change g (N.mkQ ⁅X,u⁆) = 0
    have hk : ⁅X,u⁆ ∈ LinearMap.ker N.mkQ := by rwa [Submodule.ker_mkQ]
    rw [show N.mkQ ⁅X,u⁆ = 0 from hk, map_zero]
  refine ⟨f,hg,hf,fun u ↦ ?_⟩
  have he : f.comp (LieModule.toEnd ℂ L W H) = t • f := by
    apply annihilatingLinearMap_eq_of_complementary_eigenvector n b D.complementary w
      hw.ne hw.line
    · intro X hX u
      change f ⁅H, ⁅X,u⁆⁆ = 0
      rw [leibniz_lie, map_add, hf _ (D.normalizes _ hX), hf _ hX, add_zero]
    · intro X hX u
      rw [LinearMap.smul_apply, hf _ hX, smul_zero]
    change f ⁅H,w⁆ = t • f w
    rw [hw.weight, map_smul]
  exact LinearMap.congr_fun he u

/-- In a defining module with distinct weights, every nonzero
equivariant projection to the prescribed highest weight is nonzero
on the corresponding defining vector tensored with the highest vector. -/
theorem projection {ι : Type*} (B : Basis ι ℂ E) (p : ι → ℂ)
    (hp : Function.Injective p) (hB : ∀ i, ⁅H, B i⁆ = p i • B i)
    (j : ι) (hv : TopVector b H z v) (hw : TopVector b H (p j + z) w)
    (q : E ⊗[ℂ] V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (cov : ∀ X : L, ∀ (x : E) (y : V), q (⁅X,x⁆ ⊗ₜ[ℂ] y) + q (x ⊗ₜ[ℂ] ⁅X,y⁆) = ⁅X, q (x ⊗ₜ[ℂ] y)⁆) :
    q (B j ⊗ₜ[ℂ] v) ≠ 0 := by
  obtain ⟨f, hfw, hf, ht⟩ := D.dual_vector hw
  let A : E →ₗ[ℂ] V →ₗ[ℂ] ℂ := TensorProduct.curry (f.comp q)
  have act (X : L) (x : E) (y : V) :
      A ⁅X,x⁆ y + A x ⁅X,y⁆ = f ⁅X, q (x ⊗ₜ[ℂ] y)⁆ := by
    rw [← cov, map_add]
    rfl
  intro hz
  have hzero (i : ι) : A (B i) v = 0 := by
    by_cases h : i = j
    · subst i
      exact (congrArg f hz).trans (map_zero _)
    have eq := act H (B i) v
    rw [hB, hv.weight, map_smul, LinearMap.smul_apply, map_smul, ht] at eq
    change p i * A (B i) v + z * A (B i) v = (p j + z) * A (B i) v at eq
    rw [← add_mul] at eq
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (by simpa using hp.ne h)
  let M : LieSubmodule ℂ n V :=
    { (LinearMap.flip A).ker with
      lie_mem := by
        intro X y hy
        change A.flip ⁅X.val,y⁆ = 0
        change A.flip y = 0 at hy
        apply LinearMap.ext
        intro x
        have eq := act X.val x y
        rw [hf X X.property, show A ⁅X.val,x⁆ y = 0 from LinearMap.congr_fun hy _, zero_add] at eq
        exact eq }
  have hm : v ∈ M := B.ext (fun i ↦ hzero i)
  have hle : (LieSubmodule.lieSpan ℂ n {v}).toSubmodule ≤ A.flip.ker :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hm)
  rw [lieSpan_eq_top_of_complementary_eigenvector n b D.complementary v hv.ne hv.line] at hle
  have eq : f.comp q = 0 := by
    apply TensorProduct.ext'
    intro x y
    exact LinearMap.congr_fun (show A.flip y = 0 from hle Submodule.mem_top) x
  obtain ⟨y, hy⟩ := hq w
  have he : f (q y) = 0 := LinearMap.congr_fun eq y
  rw [hy, hfw] at he
  exact one_ne_zero he

end Grading
end ClassicalFPP.SectionSeven
