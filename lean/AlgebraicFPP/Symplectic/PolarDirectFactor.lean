import AlgebraicFPP.Symplectic.PolarRotation
import AlgebraicFPP.Symplectic.PolarSpan
import Mathlib.Algebra.Lie.Prod

/-! The polar restriction criterion on a direct general linear factor. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

variable {S g : Type*} [LieRing S] [LieAlgebra ℂ S] [LieRing g] [LieAlgebra ℂ g]
    (e : ((Matrix I I ℂ) × S) ≃ₗ⁅ℂ⁆ g)

def axis : M →ₗ⁅ℂ⁆ g := e.toLieHom.comp (LieHom.inl ℂ (M) S)

def firstEquiv (S : Type*) [LieRing S] [LieAlgebra ℂ S] (σ : M ≃ₗ⁅ℂ⁆ M) :
    (M × S) ≃ₗ⁅ℂ⁆ (M × S) where
  toFun X := (σ X.1,X.2)
  invFun X := (σ.symm X.1,X.2)
  left_inv X := Prod.ext (σ.symm_apply_apply X.1) rfl
  right_inv X := Prod.ext (σ.apply_symm_apply X.1) rfl
  map_add' X Y := Prod.ext (map_add σ X.1 Y.1) rfl
  map_smul' a X := Prod.ext (map_smul σ a X.1) rfl
  map_lie' {X Y} := Prod.ext (σ.map_lie X.1 Y.1) rfl

namespace Frame
variable [Nonempty I] (D : Frame s) (b : Bool)

def onFactor : g ≃ₗ⁅ℂ⁆ g :=
  (e.symm.trans (firstEquiv S (D.blockEquiv b))).trans e

local notation "k" => D.onFactor e b
local notation "a" => axis e

theorem factor_apply (X : M) (Y : S) :
    (k) (e (X,Y)) = e (D.blockEquiv b X,Y) := by
  change e (firstEquiv S (D.blockEquiv b) (e.symm (e (X,Y)))) = _
  rw [e.symm_apply_apply]
  rfl

theorem axis_apply (X : M) : (k) ((a) X) = (a) (D.blockEquiv b X) :=
  D.factor_apply e b X 0

theorem factor_sub (X : g) :
    (k) X - X = (a) (D.blockEquiv b (e.symm X).1 - (e.symm X).1) := by
  obtain ⟨⟨A,B⟩,rfl⟩ := e.surjective X
  change (k) (e (A,B)) - e (A,B) =
    (a) (D.blockEquiv b (e.symm (e (A,B))).1 - (e.symm (e (A,B))).1)
  rw [D.factor_apply,e.symm_apply_apply,← map_sub]
  exact congrArg e (Prod.ext rfl (sub_self B))

local notation "E" => fun i j : I ↦ (a) (single i j 1)
local notation "T" => (a) D.rotation

/-- For any subspace containing the two compact matrix algebras,
the sum of the subspace, the infinitesimal orbit and the fixed
algebra is the full Lie algebra. -/
theorem transverse (K : Submodule ℂ g)
    (hc : ∀ i j : I, s i = s j → (a) (single i j 1) ∈ K) :
    Transverse (k) (T) K := by
  refine ⟨by rw [D.axis_apply,D.block_rotation_fixed],?_⟩
  have ht (i j : I) :
      ⁅(E) i j,(T)⁆ = D.coeff j • (E) i (D.mate j) -
        D.coeff (D.mate i) • (E) (D.mate i) j := by
    rw [← LieHom.map_lie,D.rotation_bracket,map_sub,map_smul,map_smul]
  have hf (i : I) : (k) ((E) i (D.mate i) - (E) (D.mate i) i) =
      (E) i (D.mate i) - (E) (D.mate i) i := by
    rw [← map_sub,D.axis_apply,D.block_rotation]
  have hu := D.unit_mem (k) (T) K (E) hc ht hf
  intro Z
  obtain ⟨⟨X,Y⟩,rfl⟩ := e.surjective Z
  change e (X,Y) ∈ tangentSpace (k) (T) K
  have hs : e (X,Y) = (a) X + e (0,Y) := by
    change e (X,Y) = e (X,0) + e (0,Y)
    rw [← map_add]
    exact congrArg e (Prod.ext (add_zero X).symm (zero_add Y).symm)
  rw [hs]
  apply Submodule.add_mem
  · rw [matrix_expansion X,map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hu i j)
  exact fixed_mem _ _ _ (by rw [D.factor_apply,map_zero])

end Frame
end ClassicalFPP.PolarRestriction
