import AlgebraicFPP.CompactDifferential
import AlgebraicFPP.SphericalReciprocity
import AlgebraicFPP.Symplectic.TraceCoordinates
import AlgebraicFPP.Coordinates

/-! Frobenius reciprocity for an ordinary induced representation
with a one-dimensional inducing representation. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open CompactMultiplicity
variable {Y : GK.{0} R.pair} {q : LieSubalgebra ℂ l}

/-- The tangent coordinates imply the sum of the parabolic and compact
Lie algebras is the full Lie algebra. -/
theorem parabolic_compact_sum [FiniteDimensional ℂ l] (R : P.Presentation)
    (t : TraceCoordinates P q) (Z : l) :
    ∃ U : q, ∃ k : R.pair.group.Lie, Z = U.val + R.pair.embedding k := by
  obtain ⟨k,hk⟩ := R.onto (∑ i, t.coefficient i Z • t.tangent i)
  refine ⟨t.projection Z,k,?_⟩
  rw [← R.embedding,hk,map_sum]
  simp only [map_smul]
  exact t.decompose Z

/-- A compact intertwiner into the induced representation intertwines
the full Lie algebras if its evaluation at the identity intertwines the
inducing parabolic actions. -/
theorem intertwines_of_evaluation
    (hspan : ∀ Z : l, ∃ U : q, ∃ k : R.pair.group.Lie, Z = U.val + R.pair.embedding k)
    (T : Y.V →ₗ[ℂ] X.V)
    (hK : ∀ k w, T (Y.compactAction k w) = X.compactAction k (T w))
    (hq : ∀ (U : q) w, F.value (T (Y.lieAction U.val w)) =
      F.value (X.lieAction U.val (T w)))
    (Z : l) (w : Y.V) :
    T (Y.lieAction Z w) = X.lieAction Z (T w) := by
  have h (U : l) (v : Y.V) :
      F.value (T (Y.lieAction U v)) = F.value (X.lieAction U (T v)) := by
    obtain ⟨W,k,rfl⟩ := hspan U
    simp only [map_add,LinearMap.add_apply,compact_differential Y X T hK,hq]
  apply F.separates
  intro k
  rw [← hK,Y.isGK.2.1,X.isGK.2.1,← hK,h]

/-- An invariant functional for the compact inducing subgroup satisfying
the infinitesimal character law of the inducing line gives a unique
morphism into the induced module. -/
theorem existsUnique_map
    (hspan : ∀ Z : l, ∃ U : q, ∃ k : R.pair.group.Lie, Z = U.val + R.pair.embedding k)
    (χ : q → ℂ) (hχ : ∀ (U : q) v, F.value (X.lieAction U.val v) = χ U * F.value v)
    (φ : Module.Dual ℂ Y.V)
    (hM : ∀ m ∈ M, ∀ w, φ (Y.compactAction m w) = φ w)
    (hφ : ∀ (U : q) w, φ (Y.lieAction U.val w) = χ U * φ w) :
    ∃! f : Y ⟶ X, ∀ w, F.value (GK.linear f w) = φ w := by
  let c := (Representations.coaction (P := P) (R := R) Y)
  have hc : R.action c = Y.compactAction := Representations.action_coaction Y
  have hm : ∀ m ∈ M, ∀ w, φ (R.action c m w) = φ w := by rw [hc]; exact hM
  let T := F.coefficient c φ hm
  have ht (w) : F.value (T w) = φ w := F.value_coefficient c φ hm w
  have hk (k : R.K) (w) :
      T.toLinearMap (Y.compactAction k w) = X.compactAction k (T.toLinearMap w) := by
    rw [← hc]
    exact T.isIntertwining _ _ k w
  have hq (U : q) (w) :
      F.value (T.toLinearMap (Y.lieAction U.val w)) =
        F.value (X.lieAction U.val (T.toLinearMap w)) := by
    change F.value (T _) = F.value (X.lieAction _ (T w))
    rw [ht,hφ,hχ,ht]
  let f : Y ⟶ X := (GK.ofLinear T.toLinearMap hk
    (F.intertwines_of_evaluation hspan T.toLinearMap hk hq))
  have hf (w) : F.value (GK.linear f w) = φ w := ht w
  refine ⟨f,hf,?_⟩
  intro g hg
  apply GK.hom_ext
  apply LinearMap.ext
  intro w
  apply F.separates
  intro k
  rw [← GK.group,← GK.group,hg,hf]

end CompactInduction
end SectionNine
end ClassicalFPP
